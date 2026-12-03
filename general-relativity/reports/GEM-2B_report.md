# GEM-2B · Agent B's report (Lean prompt 2, Gemini-physics-GUT)

Agent B's share of the author's prompt 2: the modules `Reconstruction` (C2, contract D.6), `BornExponent` (AA, D.7),
`OverlapCurved` (AB, D.8), `JointMetric` (AE, D.9) and `Coverage` (AF, D.10), with the classes A and B of each, the
predicted failures that fall in them (E-13, E-14, E-15), and the update's new claims in them (none: the claims of
U.6–U.8 are in W6, CS, AC, D-LIGHT and D-LAMBDA).

## 0 · Project, commands, results

- Toolchain `leanprover/lean4:v4.37.0-rc1`, mathlib `v4.37.0-rc1` (commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`),
  as pinned in `~/lean\gemini` (not changed). Shared definitions: `Gemini/A/Defs.lean` (agent A), imported.
- Files of agent B (all in `Gemini/B/`): `Data.lean` (generated), `JointMetric.lean`, `Reconstruction.lean`,
  `OverlapCurved.lean`, `BornExponent.lean`, `Coverage.lean` (certified), `Targets.lean` (documented goals, not
  certified). Scripts: `reports/scripts/B_gen_data.py` (data from the source files), `reports/scripts/B_report_table.py`
  (Part A of this report from the Lean files and logs). `Gemini.lean` is not changed: the session adds
  `Gemini.B.Data`, the five modules and (if wanted) `Gemini.B.Targets` to the root module.
- Commands run (Bash, `export PATH="$HOME/.elan/bin:$PATH"; cd ~/lean/gemini`):
  1. `python reports/scripts/B_gen_data.py` then `lake build Gemini.B.Data`;
  2. `lake env lean Gemini/B/<M>.lean > reports/logs/B_<M>.log` for M = JointMetric, Reconstruction, OverlapCurved,
     BornExponent, Coverage (and Data);
  3. `lake build Gemini.B.Reconstruction Gemini.B.BornExponent Gemini.B.OverlapCurved Gemini.B.JointMetric Gemini.B.Coverage`
     (needed by Targets): "Build completed successfully";
  4. `lake env lean Gemini/B/Targets.lean > reports/logs/B_Targets.log`: no error;
  5. `python reports/scripts/B_report_table.py`.
- Results: every log has 0 errors. Axiom audit (`#print axioms` for every theorem, in the logs): 194 theorems,
  every one depending only on `propext`, `Classical.choice`, `Quot.sound` (one, `Coverage.vec2_eq`, on `propext`
  alone). No `sorry`, `admit`, `axiom`, `@[implemented_by]` or `native_decide` in any certified module (checked by
  grep). Theorems per module: JointMetric 16, Reconstruction 15, OverlapCurved 54, BornExponent 15, Coverage 94.
- Claims of agent B's share: 183 (A 53, B 73, C-ML 20, C-MD 4, D 33). Certified: **88** (A 52 of 53, B 36 of 73);
  not completed in this run, with goal: **38** (A 1, B 37); blocked by missing mathematics (C-ML) **20**, by a missing
  definition (C-MD) **4**; class D **33**, listed and never labelled verified. (Updated after the Appendix B block,
  Part D: AB-4-2, 5-1, 5-2, 6-2, 7-1, 7-2, 9-3 certified.) Of the 88, four are certified only
  conditional on a named, not-certified claim (C.5): AA-2-10 (on AA-2-9, C-ML), AF-7-3 and AF-8-5 (on AF-7-2, B not
  completed, through the hypothesis `AF_7_2_stmt`), and AF-14-7's clock part takes u_min ≤ u ≤ 1 (AF-14-5's, on
  AF-14-3, C-ML) as hypotheses.

### Session update received during the run (msg_815)

Every held correction (R-02, R-03, R-DL-04, R-DL-12, R-DL-27, R-DL-28, R-DL-13, R-DL-15) is approved and applied; none
touches agent B's modules. The status note of Appendix E (new AE L98–100, EDITS.md §9) was read and applied:
JointMetric's header now states, in the author's words, that AE §§3 and 5 set the shared metric from the gradients of
waves with hyperbolic equations, "the update law of general relativity's kind, finite-speed field dynamics for the
metric, kept here as the comparison", in conflict with the same-T update premise as this model's statement. Every
AE theorem is therefore the comparison construction's mathematics, not a claim of this model; the premise it states
is named **P-AE-WAVEMETRIC** (L3, IMPORT): the metric changes where and when the waves change, at their finite speed.
No AE theorem is about time, so P-AE-WAVEMETRIC is a hypothesis of none of them. Appendix E's line numbers from old
L98 on are at old + 3 in the edited file; the docstrings keep the contract's (old) numbers.

## 1 · Rules 7 to 10 in this formalization

**Rule 7 (labels; unreviewed laws and imports).** Every physical premise is a named hypothesis or a definition named
after its B.2 ID, at its label; none is a global axiom. The results rest on these imports and unreviewed laws:
- JointMetric: P-AE-ACT (scalar field theory, IMPORT); the whole construction is P-AE-WAVEMETRIC's (L3, IMPORT).
- Reconstruction: P-C2-P05 (general relativity's comparison input, IMPORT, L3) for C2-R8-1 … R8-3; P-C2-P06
  (general relativity's proper time and geodesics, IMPORT, L3-USED) for C2-R7-1, R7-2, R7-4, as named relations.
- OverlapCurved: P-AB-HPHI ("an additional physical postulate", UNTRACED; law list), P-AB-SRC, P-AB-GEOM (UNTRACED),
  P-AB-SP (IMPORT), P-AB-CAL (λ = 4πG, IMPORT, an anchor), P-L1-PROB (IMPORT).
- BornExponent: P-L1-VOL, P-AA-LOC, P-AA-SAMPLE, P-AA-ISO, P-AA-TRANS (UNTRACED; AA's own label "HYPOTHESIS");
  P-W6-TDSE (IMPORT). The Born rule is DERIVED here on these premises (AA-2-11), conditional on AA-2-9 (C-ML).
- Coverage: AF's roots P-AF-SCCOV, P-AF-OVL, P-AF-C1, P-AF-FC1, P-AF-J13, P-AF-FG1, P-AF-HIST (UNTRACED; the roots
  are not in the package, A.5 item 14). C1's reset, buffer rescaling and release of E_R (AF-13-3) and C-TRIG's action
  threshold (AF-13-1) are adopted rules of the root, not derived in the package: they stay on the law list; none is
  offered here as a rule (rule 10). The author's setup on the collapse is quoted in Coverage's header.

**Rule 8 (premises of general relativity touched; burden; deciding observation).**

| Module, claims | General relativity's premise touched | What the formalized mathematics shows | Observation that could decide |
|---|---|---|---|
| JointMetric, all | the metric follows the waves at their finite speed (P-AE-WAVEMETRIC, of P-L3-RET's kind) | AE's step from T^(joint) to g fails as printed even inside the comparison: M has rank ≤ 2 (AE-5-4, E-14); the defining formula gives −T_disp (AE-4-3, E-13); the closure identity V = ¼T + ¼Tr(KX) holds (AE-5-2) | the one named for P-L3-RET (contract B.7, first row): the time, at distance d, of the change in gravitational acceleration caused by a known change at the source |
| OverlapCurved, AB-9-4 (and AB-9-3, not completed) | every gravitational update retarded at c (P-L3-RET) | AB's Φ is fixed by a same-time elliptic equation; AB L169 as edited names finite propagation as general relativity's premise, not a requirement here | as above |
| OverlapCurved, AB-8-1 … 8-3, 11-3 | — (the static exterior is the comparison) | −dΦ/dℓ = −GM/r² for every B with ∫B/s² finite: inverse square in the areal radius | agreement is not a result |
| Reconstruction, C2-R8-1 … R8-3 | the Schwarzschild exterior (P-C2-P05) | the reconstruction gives the comparison's metric from the comparison's curvature; no source law | agreement is not a result (C2 L11) |
| Coverage, AF-7-2/7-3/8-5/14-* | one metric shared by every observer; field equations | FG1's flat rulers and common time; the geometry is unchanged across a C1 event that conserves E_A, X_A, P_A (AF-8-5, conditional on AF-7-2) | none named in AF (AF-C-1) |

Where the two disagree, the burden is on general relativity's premise.

**Rule 9 (what this formalization writes differently, in so many words).** (1) C2-R8-2 carries the extra
hypothesis r' > 0 (D5): it narrows the contract's signature to the case P-C2-P05 itself states; without it the
proof needs an ODE-uniqueness step not done here. (2) AF-15-4's last conjunct gains the disjunct q = 0 (D22): the
contract's statement is false at q = 0; this is an uncovered case, not a weakening of the source, whose example has
q = 1. (3) AA-2-10, AF-7-3, AF-8-5 are certified conditional on named claims (C.5). (4) Only parts are certified of
AA-3-2 (part i), AE-6-2 (its algebra), AB-5-4 (its double-integral step); the rest of each is a goal. (5) AE's
theorems are labelled the comparison construction's, by the author's decision (msg_815). Nothing else is weakened,
and no result of these modules is left out: what is not certified is listed with its goal in Part C.

**Rule 10.** No rule of physics is added to close a proof. Where a proof stops, Part C names the missing mathematics.
What is not yet understood in the documents themselves (for example how the shared metric of AE changes under the
same-T premise; AE-5-4's missing construction of g) is named, not filled.

## Part A · Every theorem of agent B's certified modules (prompt 2, item 6)

Generated by `reports/scripts/B_report_table.py` from the Lean files and the logs. For each declaration: claim ID and source location (from its docstring), the formal statement (the Lean signature), the explicit hypotheses, the proof dependencies (declarations of agent B's modules used in the proof; generated data), the compilation result with the axiom audit, and the differences from the source wording (numbered D1 …).

Declarations listed: 197.

### JointMetric (`Gemini/B/JointMetric.lean`, log `reports/logs/B_JointMetric.log`)

**`GUT.JointMetric.AE_3_2`** — AE-3-2 (AE L64–71); class A
- Statement: `(γc b₁ b₂ v₁ v₂ : ℝ) : (b₁ + γc * b₂ + v₁ = 0 ∧ b₂ + γc * b₁ + v₂ = 0) ↔ (!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![b₁, b₂] + ![v₁, v₂] = 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_3_3`** — AE-3-3 (AE L73–76; RM L36, L71, L155–159); class A
- Statement: `(γc : ℝ) (h : |γc| < 1) : (!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 - γc ^ 2 ∧ 0 < 1 - γc ^ 2 ∧ (!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / (1 - γc ^ 2)) • !![1, -γc; -γc, 1]) = 1`
- Hypotheses: `(h : |γc| < 1)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_3_4`** — AE-3-4 (AE L78–80); class A
- Statement: `(γc : ℝ) (h : |γc| < 1) (b v : Fin 2 → ℝ) (hK : (!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b + v = 0) : b = -(((1 / (1 - γc ^ 2)) • !![1, -γc; -γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)`
- Hypotheses: `(h : |γc| < 1)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_4_2`** — AE-4-2 (AE L88–90); class A
- Statement: `(γc Vv ε : ℝ) (d₁ d₂ : Fin 4 → ℝ) (Gi h : Matrix (Fin 4) (Fin 4) ℝ) (hh : h.transpose = h) : Lof γc Vv d₁ d₂ (Gi + ε • h) = Lof γc Vv d₁ d₂ Gi + ε * ∑ μ, ∑ ν, h μ ν * dLof γc d₁ d₂ μ ν`
- Hypotheses: `(hh : h.transpose = h)`
- Dependencies: `Lof`, `dLof`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_4_3_as_printed`** — AE-4-3 (AE L92–94); class -
- Statement: `: Prop := ∀ (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ), IsUnit g.det → Tform γc Vv d₁ d₂ g = Tdisp γc Vv d₁ d₂ g`
- Hypotheses: none beyond the typed arguments
- Dependencies: `Tdisp`, `Tform`
- Result: checked, no error (a Prop, stated; no axiom audit applies)
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_4_3_computed`** — AE-4-3 (AE L92–94); class A
- Statement: `(γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det) : Tform γc Vv d₁ d₂ g = -Tdisp γc Vv d₁ d₂ g`
- Hypotheses: `(hg : IsUnit g.det)`
- Dependencies: `Mkin`, `Tdisp`, `Tform`, `dLof`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D1. PF E-13 decided: the defining formula AE L86 gives T = −T_disp; the printed T (AE L94) is the negative. Certified in the computed form; the printed relation is kept as the Prop `AE_4_3_as_printed` and refuted (`AE_4_3_as_printed_false`).

**`GUT.JointMetric.AE_4_3_as_printed_fails`** — AE-4-3; class -
- Statement: `: Tform 0 0 ![0, 1, 0, 0] 0 (Matrix.diagonal ![-1, 1, 1, 1]) ≠ Tdisp 0 0 ![0, 1, 0, 0] 0 (Matrix.diagonal ![-1, 1, 1, 1])`
- Hypotheses: none beyond the typed arguments
- Dependencies: `Lof`, `Mkin`, `Tdisp`, `Tform`, `dLof`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_4_3_as_printed_false`** — AE-4-3; class -
- Statement: `: ¬ AE_4_3_as_printed`
- Hypotheses: none beyond the typed arguments
- Dependencies: `AE_4_3_as_printed_fails`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D1 (as above).

**`GUT.JointMetric.trace_inv_mul_Mkin`** — helper (mathematics, not a claim); class -
- Statement: `(γc : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (hs : g.transpose = g) : (g⁻¹ * Mkin γc d₁ d₂).trace = trKX γc d₁ d₂ g`
- Hypotheses: `(hs : g.transpose = g)`
- Dependencies: `Mkin`, `trKX`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_5_1`** — AE-5-1 (AE L102–105); class A
- Statement: `(γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det) (hs : g.transpose = g) : (g⁻¹ * Tdisp γc Vv d₁ d₂ g).trace = -trKX γc d₁ d₂ g + 4 * Vv`
- Hypotheses: `(hg : IsUnit g.det)`; `(hs : g.transpose = g)`
- Dependencies: `Lof`, `Tdisp`, `trKX`, `trace_inv_mul_Mkin`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_5_2`** — AE-5-2 (AE L107–109; RM L36, L161); class A
- Statement: `(γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det) (hs : g.transpose = g) : Vv = 1 / 4 * (g⁻¹ * Tdisp γc Vv d₁ d₂ g).trace + 1 / 4 * trKX γc d₁ d₂ g`
- Hypotheses: `(hg : IsUnit g.det)`; `(hs : g.transpose = g)`
- Dependencies: `AE_5_1`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_5_3`** — AE-5-3 (AE L111–121); class A
- Statement: `(γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det) (hs : g.transpose = g) : Tdisp γc Vv d₁ d₂ g - (1 / 4 * (g⁻¹ * Tdisp γc Vv d₁ d₂ g).trace) • g + (1 / 4 * trKX γc d₁ d₂ g) • g = Mkin γc d₁ d₂`
- Hypotheses: `(hg : IsUnit g.det)`; `(hs : g.transpose = g)`
- Dependencies: `AE_5_1`, `Lof`, `Tdisp`, `trKX`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_5_4_as_printed`** — AE-5-4 (AE L15, L23, L123–125); class -
- Statement: `: Prop := ∃ (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ), |γc| < 1 ∧ (Mkin γc d₁ d₂).rank = 4`
- Hypotheses: none beyond the typed arguments
- Dependencies: `Mkin`
- Result: checked, no error (a Prop, stated; no axiom audit applies)
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_5_4_computed`** — AE-5-4; class A
- Statement: `(γc : ℝ) (d₁ d₂ : Fin 4 → ℝ) : (Mkin γc d₁ d₂).rank ≤ 2`
- Hypotheses: none beyond the typed arguments
- Dependencies: `Mkin`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D2. PF E-14 decided: M = ΣK_ab∂ϕ_a⊗∂ϕ_b has rank ≤ 2, so the printed 'complete rank-4 … uniquely determining g up to Ω²' (AE L123–125) fails; M^(ortho) is not defined (UD). The contract's `theorem AE_5_4_as_printed` is a Prop here, refuted.

**`GUT.JointMetric.AE_5_4_as_printed_fails`** — AE-5-4; class -
- Statement: `: ¬ ∃ (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ), (Mkin γc d₁ d₂).rank = 4`
- Hypotheses: none beyond the typed arguments
- Dependencies: `AE_5_4_computed`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.JointMetric.AE_5_4_as_printed_false`** — AE-5-4; class -
- Statement: `: ¬ AE_5_4_as_printed`
- Hypotheses: none beyond the typed arguments
- Dependencies: `AE_5_4_as_printed_fails`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D2 (as above).

**`GUT.JointMetric.AE_6_2_algebra`** — AE-6-2 (AE L138–142); class C-ML
- Statement: `(γc : ℝ) : 0 < 1 - γc ^ 2 ↔ -1 < γc ∧ γc < 1`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D4. Only the finite algebra of AE-6-2 (C-ML, UD E-37) is certified.

**`GUT.JointMetric.AE_8_1`** — AE-8-1 (AE L158–242); class A
- Statement: `: let g : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal BData.ae_gdiag let d₁ : Fin 4 → ℚ := BData.ae_d1 let d₂ : Fin 4 → ℚ := BData.ae_d2 let γc : ℚ := BData.ae_gamma let X := fun a b : Fin 4 → ℚ => a ⬝ᵥ (g *ᵥ b) let L := 1 / 2 * X d₁ d₁ + 1 / 2 * X d₂ d₂ + γc * X d₁ d₂ - BData.ae_V let T := Matrix.of (fun μ ν => d₁ μ * d₁ ν + d₂ μ * d₂ ν + γc * (d₁ μ * d₂ ν + d₂ μ * d₁ ν)) - L • g 1 / 4 * (g * T).trace + 1 / 4 * (X d₁ d₁ + X d₂ d₂ + 2 * γc * X d₁ d₂) = BData.ae_V`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only; data `BData.ae_V`, `BData.ae_d1`, `BData.ae_d2`, `BData.ae_gamma`, `BData.ae_gdiag`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D3. The script's data are generated constants of `Gemini.B.Data` (AE L168–184), not literals; values identical to the contract's.

### Reconstruction (`Gemini/B/Reconstruction.lean`, log `reports/logs/B_Reconstruction.log`)

**`GUT.Reconstruction.pd_comp1`** — helper (mathematics, not a claim); class -
- Statement: `(φ : ℝ → ℝ) (x : X4) (hφ : DifferentiableAt ℝ φ (x 1)) (μ : Fin 4) : pd (fun y => φ (y 1)) μ x = if μ = 1 then deriv φ (x 1) else 0`
- Hypotheses: `(hφ : DifferentiableAt ℝ φ (x 1))`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.pd_const`** — helper (mathematics, not a claim); class -
- Statement: `(a : ℝ) (x : X4) (μ : Fin 4) : pd (fun _ => a) μ x = 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.inv_diag4`** — helper (mathematics, not a claim); class -
- Statement: `(v : Fin 4 → ℝ) (hv : ∀ i, v i ≠ 0) : (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i => (v i)⁻¹)`
- Hypotheses: `(hv : ∀ i, v i ≠ 0)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.C2_R7_1`** — C2-R7-1 (C2 L277–281; RT C2 L102–104); class A
- Statement: `(NA NB dt ν : ℝ) (hA : 0 < NA) (hB : 0 < NB) (hdt : 0 < dt) (hν : 0 < ν) : (NB * dt) / (NA * dt) = NB / NA ∧ (ν / (NB * dt)) / (ν / (NA * dt)) = NA / NB`
- Hypotheses: `(hA : 0 < NA)`; `(hB : 0 < NB)`; `(hdt : 0 < dt)`; `(hν : 0 < ν)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D30. P-C2-P06 (general relativity's, L3-USED) enters as the stated relations; the package's own clock relations are the work integral's (CS-6-1).

**`GUT.Reconstruction.C2_R7_4`** — C2-R7-4 (C2 L285–287); class A
- Statement: `(N c ε td ld : ℝ) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hεN : N < ε) (hnorm : -(N ^ 2) * c ^ 2 * td ^ 2 + ld ^ 2 = -(c ^ 2)) (htd : td = ε / N ^ 2) : ld ^ 2 = c ^ 2 * (ε ^ 2 / N ^ 2 - 1) ∧ (0 < ld → ε = N / Real.sqrt (1 - (ld * N / ε) ^ 2 / c ^ 2))`
- Hypotheses: `(hN : 0 < N)`; `(hc : 0 < c)`; `(hε : 0 < ε)`; `(hεN : N < ε)`; `(hnorm : -(N ^ 2) * c ^ 2 * td ^ 2 + ld ^ 2 = -(c ^ 2))`; `(htd : td = ε / N ^ 2)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.C2_R8_3`** — C2-R8-3 (C2 L293–297; RT C2 L98); class A
- Statement: `(m r : ℝ) (hm : 0 < m) (hr : 2 * m < r) : let v := Real.sqrt (1 - 2 * m / r) v ^ 2 = 1 - 2 * m / r ∧ (1 / v) ^ 2 = 1 / (1 - 2 * m / r) ∧ (m / r ^ 2) * v / (v * r) = m / r ^ 3 ∧ (1 - v ^ 2) / r ^ 2 = 2 * m / r ^ 3`
- Hypotheses: `(hm : 0 < m)`; `(hr : 2 * m < r)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.C2_R5_1`** — C2-R5-1 (C2 L245–253; RT C2 L44); class B
- Statement: `(N r : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hN : ContDiff ℝ 1 N) (hr : ContDiff ℝ 1 r) (x : X4) (hNx : 0 < N (x 1)) (hrx : 0 < r (x 1)) (hθ : 0 < x 2 ∧ x 2 < π) : let g := staticNl N r c let l := x 1 Γ g x 0 0 1 = deriv N l / N l ∧ Γ g x 1 0 0 = c ^ 2 * N l * deriv N l ∧ Γ g x 2 2 1 = deriv r l / r l ∧ Γ g x 1 2 2 = -(r l * deriv r l)`
- Hypotheses: `(hc : 0 < c)`; `(hN : ContDiff ℝ 1 N)`; `(hr : ContDiff ℝ 1 r)`; `(hNx : 0 < N (x 1))`; `(hrx : 0 < r (x 1))`; `(hθ : 0 < x 2 ∧ x 2 < π)`
- Dependencies: `inv_diag4`, `pd_comp1`, `pd_const`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D7. As the contract; the let-variable l = x 1 is unfolded.

**`GUT.Reconstruction.C2_R6_2`** — C2-R6-2 (C2 L273); class B
- Statement: `(r ℓ : ℝ → ℝ) (ρ₀ : ℝ) (hr : ContDiff ℝ 1 r) (hinv : ∀ s, r (ℓ s) = s) (hℓ : DifferentiableAt ℝ ℓ ρ₀) (hpos : 0 < deriv r (ℓ ρ₀)) : deriv ℓ ρ₀ = 1 / deriv r (ℓ ρ₀)`
- Hypotheses: `(hr : ContDiff ℝ 1 r)`; `(hinv : ∀ s, r (ℓ s) = s)`; `(hℓ : DifferentiableAt ℝ ℓ ρ₀)`; `(hpos : 0 < deriv r (ℓ ρ₀))`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.C2_R7_2`** — C2-R7-2 (C2 L283; RT C2 L104); class B
- Statement: `(N t : ℝ → ℝ) (c L : ℝ) (hc : 0 < c) (hN : Continuous N) (hpos : ∀ l, 0 < N l) (ht : ∀ l, HasDerivAt t (1 / (c * N l)) l) : t L - t 0 = 1 / c * ∫ l in (0 : ℝ)..L, 1 / N l`
- Hypotheses: `(hc : 0 < c)`; `(hN : Continuous N)`; `(hpos : ∀ l, 0 < N l)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.C2_R8_1`** — C2-R8-1 (C2 L291; RT C2 L94–96; RM L203); class B
- Statement: `(m : ℝ) (hm : 0 < m) (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r) (hpos : ∀ l, 2 * m < r l) (hode : ∀ l, deriv (deriv r) l = m / r l ^ 2) (hinf : Tendsto r atTop atTop) (hlim : Tendsto (deriv r) atTop (𝓝 1)) (hout : ∀ l, 0 < deriv r l) : ∀ l, deriv r l = Real.sqrt (1 - 2 * m / r l)`
- Hypotheses: `(hm : 0 < m)`; `(hr : ContDiff ℝ 2 r)`; `(hpos : ∀ l, 2 * m < r l)`; `(hode : ∀ l, deriv (deriv r) l = m / r l ^ 2)`; `(hinf : Tendsto r atTop atTop)`; `(hlim : Tendsto (deriv r) atTop (𝓝 1))`; `(hout : ∀ l, 0 < deriv r l)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.C2_R8_2`** — C2-R8-2 (C2 L293; RT C2 L94); class B
- Statement: `(m : ℝ) (hm : 0 < m) (r N : ℝ → ℝ) (hr : ContDiff ℝ 3 r) (hN : ContDiff ℝ 2 N) (hpos : ∀ l, 2 * m < r l) (hrode : ∀ l, deriv (deriv r) l = m / r l ^ 2) (hNode : ∀ l, deriv (deriv N) l = -(2 * m / r l ^ 3) * N l) (hN1 : Tendsto N atTop (𝓝 1)) (hN'0 : Tendsto (deriv N) atTop (𝓝 0)) (hv1 : Tendsto (deriv r) atTop (𝓝 1)) (hinf : Tendsto r atTop atTop) (hout : ∀ l, 0 < deriv r l) : ∀ l, N l = deriv r l`
- Hypotheses: `(hm : 0 < m)`; `(hr : ContDiff ℝ 3 r)`; `(hN : ContDiff ℝ 2 N)`; `(hpos : ∀ l, 2 * m < r l)`; `(hrode : ∀ l, deriv (deriv r) l = m / r l ^ 2)`; `(hNode : ∀ l, deriv (deriv N) l = -(2 * m / r l ^ 3) * N l)`; `(hN1 : Tendsto N atTop (𝓝 1))`; `(hN'0 : Tendsto (deriv N) atTop (𝓝 0))`; `(hv1 : Tendsto (deriv r) atTop (𝓝 1))`; `(hinf : Tendsto r atTop atTop)`; `(hout : ∀ l, 0 < deriv r l)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D5. Added the hypothesis `hout` (r' > 0), which P-C2-P05 states ('outward r' > 0', C2 L45) and the contract's signature omits; N' → 0 stays the hypothesis `hN'0` (E-22 not closed).

**`GUT.Reconstruction.C2_R9_1`** — C2-R9-1 (C2 L299–303); class B
- Statement: `(N : ℝ → ℝ) (c NA : ℝ) (hc : 0 < c) (hN : ContDiff ℝ 2 N) (hpos : ∀ l, 0 < N l) (h0 : N 0 = NA) (l : ℝ) : let a := fun s => c ^ 2 * deriv N s / N s deriv a l = c ^ 2 * (deriv (deriv N) l / N l) - a l ^ 2 / c ^ 2 ∧ N l = NA * Real.exp (1 / c ^ 2 * ∫ s in (0 : ℝ)..l, a s)`
- Hypotheses: `(hc : 0 < c)`; `(hN : ContDiff ℝ 2 N)`; `(hpos : ∀ l, 0 < N l)`; `(h0 : N 0 = NA)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.C2_R11_1`** — C2-R11-1 (C2 L311–313); class B
- Statement: `(k L : ℝ) (hk : 0 < k) : let J := fun s => Real.sin (Real.sqrt k * s) / Real.sqrt k J L = L - ∫ s in (0 : ℝ)..L, (L - s) * k * J s`
- Hypotheses: `(hk : 0 < k)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D6. C2-R11-1 is three theorems (k > 0, k = 0, k < 0: `C2_R11_1`, `_zero`, `_neg`); the Simpson run of the source is not checked (a report of a computation).

**`GUT.Reconstruction.C2_R11_1_zero`** — C2-R11-1; class -
- Statement: `(L : ℝ) : L = L - ∫ s in (0 : ℝ)..L, (L - s) * 0 * s`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Reconstruction.C2_R11_1_neg`** — C2-R11-1; class -
- Statement: `(k L : ℝ) (hk : k < 0) : let J := fun s => Real.sinh (Real.sqrt (-k) * s) / Real.sqrt (-k) J L = L - ∫ s in (0 : ℝ)..L, (L - s) * k * J s`
- Hypotheses: `(hk : k < 0)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

### OverlapCurved (`Gemini/B/OverlapCurved.lean`, log `reports/logs/B_OverlapCurved.log`)

**`GUT.OverlapCurved.contDiff_coord`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin 3) {n : WithTop ℕ∞} : ContDiff ℝ n (fun q : E3 => q i)`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_1_1`** — AB-1-1 (AB L19, L25); class A
- Statement: `(g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ψ : E3 → ℂ) (Ω : Set E3) (hΩ : MeasurableSet Ω) : ∫ x in Ω, Complex.normSq (ψ x) ∂(volG g) = ∫ x in Ω, sqrtg g x * Complex.normSq (ψ x)`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hΩ : MeasurableSet Ω)`
- Dependencies: `sqrtg`, `volG`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_7_4`** — AB-7-4 (AB L131–133); class A
- Statement: `(G M m r dΦdl : ℝ) (hr : 0 < r) (h : dΦdl = 4 * π * G * M / (4 * π * r ^ 2)) : -dΦdl = -(G * M / r ^ 2) ∧ m * -dΦdl = -(G * M * m / r ^ 2)`
- Hypotheses: `(hr : 0 < r)`; `(h : dΦdl = 4 * π * G * M / (4 * π * r ^ 2))`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_9_2`** — AB-9-2 (AB L159); class A
- Statement: `{E : Type*} [AddCommGroup E] [Module ℝ E] (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hQ : ∀ a b, Q a b = Q b a) (μ ν : E) : HasDerivAt (fun ε : ℝ => (1 / 2) * Q (μ + ε • ν) (μ + ε • ν)) (Q μ ν) 0`
- Hypotheses: `(hQ : ∀ a b, Q a b = Q b a)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_11_2`** — AB-11-2 (AB L192–205); class A
- Statement: `: let ψ := BData.ab_dim_psi; let ρ := BData.ab_dim_rho; let μ := BData.ab_dim_mu let Φ := BData.ab_dim_Phi; let lam := BData.ab_dim_lam; let G := BData.ab_dim_G let S := BData.ab_dim_S; let Q := BData.ab_dim_Q; let gΦ := BData.ab_dim_gradPhi let Mr := BData.ab_dim_Mr let m : ℚ × ℚ × ℚ := (1, 0, 0); let L : ℚ × ℚ × ℚ := (0, 1, 0); let T : ℚ × ℚ × ℚ := (0, 0, 1) ρ = 2 • ψ ∧ μ = m + ρ ∧ Φ - 2 • L = lam + μ ∧ lam = G ∧ gΦ = Φ - L ∧ Φ - L = lam + Mr - 2 • L ∧ Mr = μ + 3 • L ∧ Mr = m ∧ Q = 2 • S - m - 2 • L ∧ S - T = Q ∧ 2 • (S - L) - m = Q ∧ m + Φ = Q ∧ T + 3 • L + (S + 2 • ψ - T) = S ∧ T + 3 • L + (2 • (Φ - L) - lam) = S`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only; data `BData.ab_dim_G`, `BData.ab_dim_Mr`, `BData.ab_dim_Phi`, `BData.ab_dim_Q`, `BData.ab_dim_S`, `BData.ab_dim_gradPhi`, `BData.ab_dim_lam`, `BData.ab_dim_mu`, `BData.ab_dim_psi`, `BData.ab_dim_rho`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D10. The exponents are generated from the printed table (AB L196–205); two relations are added beside the contract's (M(r) = μ + 3L and M(r) = m, from M(r) = 4π∫μBs²ds), and ∇Φ is read from its printed row.

**`GUT.OverlapCurved.AB_11_3`** — AB-11-3 (AB L207–222); class A
- Statement: `: (∀ r ∈ ({BData.ab_r0, BData.ab_r1, BData.ab_r2, BData.ab_r3} : Finset ℚ), |numForce r - BData.ab_GM / r ^ 2| < BData.ab_relTol * (BData.ab_GM / r ^ 2)) ∧ |numForce BData.ab_r0 - BData.ab_computed0| < BData.ab_printTol ∧ |numForce BData.ab_r1 - BData.ab_computed1| < BData.ab_printTol ∧ |numForce BData.ab_r2 - BData.ab_computed2| < BData.ab_printTol ∧ |numForce BData.ab_r3 - BData.ab_computed3| < BData.ab_printTol ∧ |BData.ab_analytic0 - BData.ab_GM / BData.ab_r0 ^ 2| < BData.ab_printTol ∧ |BData.ab_analytic1 - BData.ab_GM / BData.ab_r1 ^ 2| < BData.ab_printTol ∧ |BData.ab_analytic2 - BData.ab_GM / BData.ab_r2 ^ 2| < BData.ab_printTol ∧ |BData.ab_analytic3 - BData.ab_GM / BData.ab_r3 ^ 2| < BData.ab_printTol`
- Hypotheses: none beyond the typed arguments
- Dependencies: `PhiAB`, `numForce`; data `BData.ab_GM`, `BData.ab_analytic0`, `BData.ab_analytic1`, `BData.ab_analytic2`, `BData.ab_analytic3`, `BData.ab_b`, `BData.ab_computed0`, `BData.ab_computed1`, `BData.ab_computed2`, `BData.ab_computed3`, `BData.ab_hfac`, `BData.ab_printTol`, `BData.ab_r0`, `BData.ab_r1`, `BData.ab_r2`, `BData.ab_r3`, `BData.ab_relTol`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D11. Data generated from AB L209–219; the 'Analytic Force' column is also checked against GM/r².

**`GUT.OverlapCurved.AB_11_3_label_as_printed_fails`** — AB-11-3; class -
- Statement: `: (∀ r ∈ ({BData.ab_r0, BData.ab_r1, BData.ab_r2, BData.ab_r3} : Finset ℚ), 0 < numForce r ∧ -(BData.ab_GM / r ^ 2) < 0) ∧ 0 < BData.ab_computed0 ∧ 0 < BData.ab_computed1 ∧ 0 < BData.ab_computed2 ∧ 0 < BData.ab_computed3`
- Hypotheses: none beyond the typed arguments
- Dependencies: `PhiAB`, `numForce`; data `BData.ab_GM`, `BData.ab_b`, `BData.ab_computed0`, `BData.ab_computed1`, `BData.ab_computed2`, `BData.ab_computed3`, `BData.ab_hfac`, `BData.ab_r0`, `BData.ab_r1`, `BData.ab_r2`, `BData.ab_r3`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D12. PF E-15 decided: the printed 'Computed −dΦ/dℓ' column is +dΦ/dℓ > 0 (also checked on the printed values themselves).

**`GUT.OverlapCurved.AB_1_2`** — AB-1-2 (AB L27–29); class B
- Statement: `{n : ℕ} (g : SpatialMetric) (m : Fin n → ℝ) (ψ : Fin n → E3 → ℂ) (hint : ∀ a, Integrable (fun x => Complex.normSq (ψ a x)) (volG g)) (hn : ∀ a, ∫ x, Complex.normSq (ψ a x) ∂(volG g) = 1) : ∫ x, (∑ a, m a * Complex.normSq (ψ a x)) ∂(volG g) = ∑ a, m a`
- Hypotheses: `(hn : ∀ a, ∫ x, Complex.normSq (ψ a x) ∂(volG g) = 1)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_5_4_fubini`** — AB-5-4 (AB L83–85); class B
- Statement: `(g : SpatialMetric) (lam mA mB : ℝ) (K : E3 → E3 → ℝ) (ψA ψB : E3 → ℂ) (ΦB : E3 → ℝ) (hΦB : ∀ x, ΦB x = -lam * ∫ y, K x y * (mB * Complex.normSq (ψB y)) * sqrtg g y) (hint : Integrable (fun p : E3 × E3 => Complex.normSq (ψA p.1) * K p.1 p.2 * Complex.normSq (ψB p.2) * sqrtg g p.1 * sqrtg g p.2)) : ∫ x, mA * Complex.normSq (ψA x) * ΦB x * sqrtg g x = -lam * mA * mB * ∫ x, ∫ y, Complex.normSq (ψA x) * K x y * Complex.normSq (ψB y) * sqrtg g x * sqrtg g y`
- Hypotheses: none beyond the typed arguments
- Dependencies: `sqrtg`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D8. Only AB-5-4's double-integral step (AB-5-4 is C-ML, E-49); formalized as an iterated integral, so no Fubini exchange is needed and the hypothesis `hint` is unused.

**`GUT.OverlapCurved.AB_6_1`** — AB-6-1 (AB L93); class B
- Statement: `(B r θ : ℝ) (hB : 0 < B) (hr : 0 < r) (hθ : 0 < θ ∧ θ < π) : (Matrix.diagonal ![B ^ 2, r ^ 2, r ^ 2 * Real.sin θ ^ 2]).det = B ^ 2 * r ^ 4 * Real.sin θ ^ 2 ∧ Real.sqrt (B ^ 2 * r ^ 4 * Real.sin θ ^ 2) = B * r ^ 2 * Real.sin θ ∧ ∫ ϑ in (0 : ℝ)..π, ∫ ϕ in (0 : ℝ)..(2 * π), r ^ 2 * Real.sin ϑ = 4 * π * r ^ 2`
- Hypotheses: `(hB : 0 < B)`; `(hr : 0 < r)`; `(hθ : 0 < θ ∧ θ < π)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_8_1`** — AB-8-1 (AB L139); class B
- Statement: `(G M : ℝ) (B : ℝ → ℝ) (hB : Continuous B) (hpos : ∀ s, 0 < B s) (r₀ : ℝ) (hr₀ : 0 < r₀) (hint : IntegrableOn (fun s => B s / s ^ 2) (Ioi r₀)) (r : ℝ) (hr : r₀ < r) : HasDerivAt (fun r => -G * M * ∫ s in Ioi r, B s / s ^ 2) (G * M * B r / r ^ 2) r ∧ -(1 / B r) * (G * M * B r / r ^ 2) = -(G * M / r ^ 2)`
- Hypotheses: `(hB : Continuous B)`; `(hpos : ∀ s, 0 < B s)`; `(hr₀ : 0 < r₀)`; `(hint : IntegrableOn (fun s => B s / s ^ 2) (Ioi r₀))`; `(hr : r₀ < r)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D13. The convergence of ∫_r^∞B/s² (E-21) is the hypothesis `hint`, as the contract.

**`GUT.OverlapCurved.AB_8_2`** — AB-8-2 (AB L143); class B
- Statement: `(G M m r : ℝ) (hr : 0 < r) : -G * M * ∫ s in Ioi r, 1 / s ^ 2 = -(G * M / r) ∧ -deriv (fun r => -(G * M * m / r)) r = -(G * M * m / r ^ 2)`
- Hypotheses: `(hr : 0 < r)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_8_3`** — AB-8-3 (AB L147–151); class B
- Statement: `(G M b r₀ r : ℝ) (hb : 0 < b) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) : -G * M * (∫ s in Ioi r, (1 + b / s) / s ^ 2) = -G * M * (1 / r + b / (2 * r ^ 2)) ∧ deriv (fun r => -G * M * (1 / r + b / (2 * r ^ 2))) r = G * M * (1 / r ^ 2 + b / r ^ 3) ∧ G * M * (1 / r ^ 2 + b / r ^ 3) / (1 + b / r) = G * M / r ^ 2 ∧ ∫ s in r₀..r, (1 + b / s) = r - r₀ + b * Real.log (r / r₀)`
- Hypotheses: `(hb : 0 < b)`; `(hr₀ : 0 < r₀)`; `(hr : r₀ ≤ r)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_9_4`** — AB-9-4 (AB L159); class B
- Statement: `(g : SpatialMetric) (ψ : ℝ → E3 → ℂ) (t₀ t₁ : ℝ) (h : t₀ ≤ t₁) (hn : ∀ t, ∫ x, Complex.normSq (ψ t x) * sqrtg g x = 1) : ∫ t in t₀..t₁, ∫ x, Complex.normSq (ψ t x) * sqrtg g x = t₁ - t₀`
- Hypotheses: `(h : t₀ ≤ t₁)`; `(hn : ∀ t, ∫ x, Complex.normSq (ψ t x) * sqrtg g x = 1)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_6_3`** — AB-6-3 (AB L101–103); class B
- Statement: `(B μ φ : ℝ → ℝ) (lam : ℝ) (hB : ContDiff ℝ 1 B) (hBpos : ∀ r, 0 < B r) (hμ : Continuous μ) (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (heq : ∀ r > 0, 1 / (B r * r ^ 2) * deriv (fun s => s ^ 2 / B s * deriv φ s) r = lam * μ r) (hreg : Tendsto (fun r => r ^ 2 / B r * deriv φ r) (𝓝[>] 0) (𝓝 0)) (r : ℝ) (hr : 0 < r) : 1 / B r * deriv φ r = lam * (4 * π * ∫ s in (0 : ℝ)..r, μ s * B s * s ^ 2) / (4 * π * r ^ 2)`
- Hypotheses: `(hB : ContDiff ℝ 1 B)`; `(hBpos : ∀ r, 0 < B r)`; `(hμ : Continuous μ)`; `(hφ : ContDiffOn ℝ 2 φ (Ioi 0))`; `(heq : ∀ r > 0, 1 / (B r * r ^ 2) * deriv (fun s => s ^ 2 / B s * deriv φ s) r = lam * μ r)`; `(hreg : Tendsto (fun r => r ^ 2 / B r * deriv φ r) (𝓝[>] 0) (𝓝 0))`; `(hr : 0 < r)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_6_4`** — AB-6-4 (AB L107–109); class B
- Statement: `(B μ φ : ℝ → ℝ) (lam R₀ M : ℝ) (hB : ContDiff ℝ 1 B) (hBpos : ∀ r, 0 < B r) (hμ : Continuous μ) (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (heq : ∀ r > 0, 1 / (B r * r ^ 2) * deriv (fun s => s ^ 2 / B s * deriv φ s) r = lam * μ r) (hreg : Tendsto (fun r => r ^ 2 / B r * deriv φ r) (𝓝[>] 0) (𝓝 0)) (hM : ∀ r ≥ R₀, 4 * π * ∫ s in (0 : ℝ)..r, μ s * B s * s ^ 2 = M) (r : ℝ) (hr : R₀ ≤ r) (hr0 : 0 < r) : 1 / B r * deriv φ r = lam * M / (4 * π * r ^ 2) ∧ ∫ ϑ in (0 : ℝ)..π, ∫ ϕ in (0 : ℝ)..(2 * π), 1 / B r * deriv φ r * (r ^ 2 * Real.sin ϑ) = lam * M`
- Hypotheses: `(hB : ContDiff ℝ 1 B)`; `(hBpos : ∀ r, 0 < B r)`; `(hμ : Continuous μ)`; `(hφ : ContDiffOn ℝ 2 φ (Ioi 0))`; `(heq : ∀ r > 0, 1 / (B r * r ^ 2) * deriv (fun s => s ^ 2 / B s * deriv φ s) r = lam * μ r)`; `(hreg : Tendsto (fun r => r ^ 2 / B r * deriv φ r) (𝓝[>] 0) (𝓝 0))`; `(hM : ∀ r ≥ R₀, 4 * π * ∫ s in (0 : ℝ)..r, μ s * B s * s ^ 2 = M)`; `(hr : R₀ ≤ r)`; `(hr0 : 0 < r)`
- Dependencies: `AB_6_3`, `SpatialMetric`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D9. (ii) is the integral of the radial component over S_r; the source's 'flux' wording is UNTRACED (the author's 'No flux' words).

**`GUT.OverlapCurved.det_contDiff`** — helper (mathematics, not a claim); class -
- Statement: `: ContDiff ℝ 1 (fun x => (g.γ x).det)`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.inv_entry_contDiffAt`** — helper (mathematics, not a claim); class -
- Statement: `(x : E3) (hx : (g.γ x).det ≠ 0) (i j : Fin 3) : ContDiffAt ℝ 1 (fun y => (g.γ y)⁻¹ i j) x`
- Hypotheses: `(hx : (g.γ x).det ≠ 0)`
- Dependencies: `det_contDiff`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.sqrtg_contDiffAt`** — helper (mathematics, not a claim); class -
- Statement: `(x : E3) (hx : 0 < (g.γ x).det) : ContDiffAt ℝ 1 (sqrtg g) x`
- Hypotheses: `(hx : 0 < (g.γ x).det)`
- Dependencies: `det_contDiff`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.pdx_contDiff`** — helper (mathematics, not a claim); class -
- Statement: `(Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (j : Fin 3) : ContDiff ℝ 1 (fun y => pdx Φ j y)`
- Hypotheses: `(hΦ : ContDiff ℝ 2 Φ)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.wgrad_contDiffAt`** — helper (mathematics, not a claim); class -
- Statement: `(Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (x : E3) (hx : 0 < (g.γ x).det) (i : Fin 3) : ContDiffAt ℝ 1 (wgrad g Φ i) x`
- Hypotheses: `(hΦ : ContDiff ℝ 2 Φ)`; `(hx : 0 < (g.γ x).det)`
- Dependencies: `inv_entry_contDiffAt`, `pdx_contDiff`, `sqrtg_contDiffAt`, `wgrad`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.wgrad_contDiffOn`** — helper (mathematics, not a claim); class -
- Statement: `(Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (U : Set E3) (hU : ∀ x ∈ U, 0 < (g.γ x).det) (i : Fin 3) : ContDiffOn ℝ 1 (wgrad g Φ i) U`
- Hypotheses: `(hΦ : ContDiff ℝ 2 Φ)`; `(hU : ∀ x ∈ U, 0 < (g.γ x).det)`
- Dependencies: `wgrad_contDiffAt`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.pdx_wgrad_continuousOn`** — helper (mathematics, not a claim); class -
- Statement: `(Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (U : Set E3) (hUo : IsOpen U) (hU : ∀ x ∈ U, 0 < (g.γ x).det) (i : Fin 3) : ContinuousOn (fun x => pdx (wgrad g Φ i) i x) U`
- Hypotheses: `(hΦ : ContDiff ℝ 2 Φ)`; `(hUo : IsOpen U)`; `(hU : ∀ x ∈ U, 0 < (g.γ x).det)`
- Dependencies: `wgrad_contDiffOn`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.gradG_sqrtg`** — helper (mathematics, not a claim); class -
- Statement: `(Φ Ψ : E3 → ℝ) (x : E3) : gradG g Φ Ψ x * sqrtg g x = ∑ i, pdx Φ i x * wgrad g Ψ i x`
- Hypotheses: none beyond the typed arguments
- Dependencies: `gradG`, `wgrad`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.gradG_symm`** — helper (mathematics, not a claim); class -
- Statement: `(Φ Ψ : E3 → ℝ) (x : E3) : gradG g Φ Ψ x = gradG g Ψ Φ x`
- Hypotheses: none beyond the typed arguments
- Dependencies: `gradG`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.div_wgrad`** — helper (mathematics, not a claim); class -
- Statement: `(Φ : E3 → ℝ) (x : E3) (hx : sqrtg g x ≠ 0) : ∑ i, pdx (wgrad g Φ i) i x = sqrtg g x * lapG g Φ x`
- Hypotheses: `(hx : sqrtg g x ≠ 0)`
- Dependencies: `lapG`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.cs_mul_integrable`** — helper (mathematics, not a claim); class -
- Statement: `(δ w : E3 → ℝ) (U : Set E3) (hU : IsOpen U) (hδ : Continuous δ) (hc : HasCompactSupport δ) (hs : tsupport δ ⊆ U) (hw : ContinuousOn w U) : Integrable (fun x => δ x * w x)`
- Hypotheses: `(hU : IsOpen U)`; `(hδ : Continuous δ)`; `(hc : HasCompactSupport δ)`; `(hs : tsupport δ ⊆ U)`; `(hw : ContinuousOn w U)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.pdx_test`** — helper (mathematics, not a claim); class -
- Statement: `(δ : E3 → ℝ) (hδ : ContDiff ℝ (⊤ : ℕ∞) δ) (hc : HasCompactSupport δ) (i : Fin 3) : Continuous (fun x => pdx δ i x) ∧ HasCompactSupport (fun x => pdx δ i x) ∧ tsupport (fun x => pdx δ i x) ⊆ tsupport δ`
- Hypotheses: `(hδ : ContDiff ℝ (⊤ : ℕ∞) δ)`; `(hc : HasCompactSupport δ)`
- Dependencies: `pdx`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.eq_zero_of_test`** — helper (mathematics, not a claim); class -
- Statement: `(U : Set E3) (hU : IsOpen U) (f : E3 → ℝ) (hf : ContinuousOn f U) (h : ∀ δ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) δ → HasCompactSupport δ → tsupport δ ⊆ U → ∫ x, δ x * f x = 0) : ∀ x ∈ U, f x = 0`
- Hypotheses: `(hU : IsOpen U)`; `(hf : ContinuousOn f U)`; `(h : ∀ δ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) δ → HasCompactSupport δ → tsupport δ ⊆ U → ∫ x, δ x * f x = 0)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_5_1`** — AB-5-1 (AB L67–71); class B
- Statement: `(g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (lam : ℝ) (hlam : 0 < lam) (μ Φ : E3 → ℝ) (hΦ : ContDiff ℝ 2 Φ) (hP : ∀ x, lapG g Φ x = lam * μ x) (hB : IBPClass g Φ Φ) : ∫ x, gradG g Φ Φ x * sqrtg g x = -lam * ∫ x, μ x * Φ x * sqrtg g x ∧ HPhi g lam μ Φ = 1 / 2 * ∫ x, μ x * Φ x * sqrtg g x ∧ HPhi g lam μ Φ = -(1 / (2 * lam)) * ∫ x, gradG g Φ Φ x * sqrtg g x`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hlam : 0 < lam)`; `(hΦ : ContDiff ℝ 2 Φ)`; `(hP : ∀ x, lapG g Φ x = lam * μ x)`; `(hB : IBPClass g Φ Φ)`
- Dependencies: `HPhi`, `div_wgrad`, `gradG`, `gradG_sqrtg`, `pdx`, `sqrtg`, `wgrad`, `wgrad_contDiffAt`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D34. As the contract; the symmetry of γ⁻¹ comes from `SpatialMetric.hsymm`.

**`GUT.OverlapCurved.AB_5_2`** — AB-5-2 (AB L75–77); class B
- Statement: `(g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (lam : ℝ) (hlam : 0 < lam) (μA μB ΦA ΦB : E3 → ℝ) (hA : ContDiff ℝ 2 ΦA) (hB : ContDiff ℝ 2 ΦB) (hPA : ∀ x, lapG g ΦA x = lam * μA x) (hPB : ∀ x, lapG g ΦB x = lam * μB x) (hIBP : IBPClass g ΦA ΦA ∧ IBPClass g ΦA ΦB ∧ IBPClass g ΦB ΦA ∧ IBPClass g ΦB ΦB) : ∫ x, μA x * ΦB x * sqrtg g x = ∫ x, μB x * ΦA x * sqrtg g x ∧ ∫ x, μA x * ΦB x * sqrtg g x = -(1 / lam) * ∫ x, gradG g ΦA ΦB x * sqrtg g x ∧ HPhi g lam (μA + μB) (ΦA + ΦB) = HPhi g lam μA ΦA + HPhi g lam μB ΦB + ∫ x, μA x * ΦB x * sqrtg g x`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hlam : 0 < lam)`; `(hA : ContDiff ℝ 2 ΦA)`; `(hB : ContDiff ℝ 2 ΦB)`; `(hPA : ∀ x, lapG g ΦA x = lam * μA x)`; `(hPB : ∀ x, lapG g ΦB x = lam * μB x)`; `(hIBP : IBPClass g ΦA ΦA ∧ IBPClass g ΦA ΦB ∧ IBPClass g ΦB ΦA ∧ IBPClass g ΦB ΦB)`
- Dependencies: `HPhi`, `IBPClass`, `div_wgrad`, `gradG`, `gradG_sqrtg`, `gradG_symm`, `lapG`, `pdx`, `sqrtg`, `wgrad`, `wgrad_contDiffAt`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D34 (as AB_5_1).

**`GUT.OverlapCurved.pdx_add_smul`** — helper (mathematics, not a claim); class -
- Statement: `(Φ δ : E3 → ℝ) (hΦ : Differentiable ℝ Φ) (hδ : Differentiable ℝ δ) (ε : ℝ) (i : Fin 3) (x : E3) : pdx (Φ + ε • δ) i x = pdx Φ i x + ε * pdx δ i x`
- Hypotheses: `(hΦ : Differentiable ℝ Φ)`; `(hδ : Differentiable ℝ δ)`
- Dependencies: `pdx`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.gradG_add_smul`** — helper (mathematics, not a claim); class -
- Statement: `(g : SpatialMetric) (Φ δ : E3 → ℝ) (hΦ : Differentiable ℝ Φ) (hδ : Differentiable ℝ δ) (ε : ℝ) (x : E3) : gradG g (Φ + ε • δ) (Φ + ε • δ) x = gradG g Φ Φ x + ε * (gradG g Φ δ x + gradG g δ Φ x) + ε ^ 2 * gradG g δ δ x`
- Hypotheses: `(hΦ : Differentiable ℝ Φ)`; `(hδ : Differentiable ℝ δ)`
- Dependencies: `gradG`, `pdx_add_smul`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_4_2`** — AB-4-2 (AB L61–63); class B
- Statement: `(g : SpatialMetric) (U : Set E3) (hU : IsOpen U) (hpd : ∀ x ∈ U, (g.γ x).PosDef) (lam : ℝ) (hlam : 0 < lam) (μ Φ : E3 → ℝ) (hμ : Continuous μ) (hΦ : ContDiff ℝ 2 Φ) (hstat : ∀ δΦ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) δΦ → HasCompactSupport δΦ → tsupport δΦ ⊆ U → HasDerivAt (fun ε : ℝ => ∫ x, ((gradG g (Φ + ε • δΦ) (Φ + ε • δΦ) x / (2 * lam) + μ x * (Φ + ε • δΦ) x) - (gradG g Φ Φ x / (2 * lam) + μ x * Φ x)) * sqrtg g x) 0 0) : ∀ x ∈ U, lapG g Φ x = lam * μ x`
- Hypotheses: `(hU : IsOpen U)`; `(hpd : ∀ x ∈ U, (g.γ x).PosDef)`; `(hlam : 0 < lam)`; `(hμ : Continuous μ)`; `(hΦ : ContDiff ℝ 2 Φ)`
- Dependencies: `cs_mul_integrable`, `div_wgrad`, `eq_zero_of_test`, `gradG`, `gradG_add_smul`, `gradG_sqrtg`, `gradG_symm`, `lapG`, `pdx`, `pdx_test`, `pdx_wgrad_continuousOn`, `sqrtg`, `sqrtg_contDiffAt`, `wgrad`, `wgrad_contDiffAt`, `wgrad_contDiffOn`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D31. Test functions are C^∞, `ContDiff ℝ (⊤ : ℕ∞)`: at the pinned mathlib the contract's bare `⊤` is ω (analytic); compactly supported analytic functions vanish, so the contract's hypothesis would hold vacuously and the signed statement would be false. A signature change forced by the pinned mathlib, not a change of the claim.

**`GUT.OverlapCurved.inv_diag3`** — helper (mathematics, not a claim); class -
- Statement: `(v : Fin 3 → ℝ) (hv : ∀ i, v i ≠ 0) : (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i => (v i)⁻¹)`
- Hypotheses: `(hv : ∀ i, v i ≠ 0)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.pdx_comp0`** — helper (mathematics, not a claim); class -
- Statement: `(φ : ℝ → ℝ) (y : E3) (hφ : DifferentiableAt ℝ φ (y 0)) (j : Fin 3) : pdx (fun y => φ (y 0)) j y = if j = 0 then deriv φ (y 0) else 0`
- Hypotheses: `(hφ : DifferentiableAt ℝ φ (y 0))`
- Dependencies: `pdx`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_6_2`** — AB-6-2 (AB L97); class B
- Statement: `(B : ℝ → ℝ) (hB : ContDiff ℝ 1 B) (hBpos : ∀ r, 0 < B r) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (q : E3) (hr : 0 < q 0) (hθ : 0 < q 1 ∧ q 1 < π) : lapG (sphB B hB) (fun y => φ (y 0)) q = 1 / (B (q 0) * q 0 ^ 2) * deriv (fun s => s ^ 2 / B s * deriv φ s) (q 0)`
- Hypotheses: `(hB : ContDiff ℝ 1 B)`; `(hBpos : ∀ r, 0 < B r)`; `(hφ : ContDiff ℝ 2 φ)`; `(hr : 0 < q 0)`; `(hθ : 0 < q 1 ∧ q 1 < π)`
- Dependencies: `contDiff_coord`, `inv_diag3`, `lapG`, `pdx`, `pdx_comp0`, `sphB`, `sqrtg`, `wgrad`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D35. As the contract; the computation uses only a neighbourhood of q (r > 0, sin θ > 0).

**`GUT.OverlapCurved.slice_fderiv`** — helper (mathematics, not a claim); class -
- Statement: `{F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : ℝ × E3 → F) (t : ℝ) (x v : E3) (hG : DifferentiableAt ℝ G (t, x)) : fderiv ℝ (fun y => G (t, y)) x v = fderiv ℝ G (t, x) (0, v)`
- Hypotheses: `(hG : DifferentiableAt ℝ G (t, x))`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.wgrad_st_contDiff`** — helper (mathematics, not a claim); class -
- Statement: `(g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (Φ : ℝ → E3 → ℝ) (hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2)) (i : Fin 3) : ContDiff ℝ 1 (fun p : ℝ × E3 => wgrad g (Φ p.1) i p.2)`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2))`
- Dependencies: `inv_entry_contDiffAt`, `pdx`, `slice_fderiv`, `sqrtg`, `sqrtg_contDiffAt`, `wgrad`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.eq_zero_of_test_st`** — helper (mathematics, not a claim); class -
- Statement: `(f : ℝ × E3 → ℝ) (hf : Continuous f) (h : ∀ η : ℝ × E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → ∫ p, η p * f p = 0) : ∀ p, f p = 0`
- Hypotheses: `(hf : Continuous f)`; `(h : ∀ η : ℝ × E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → ∫ p, η p * f p = 0)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_9_3`** — AB-9-3 (AB L159); class B
- Statement: `(g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ħ m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) (ψ : ℝ → E3 → ℂ) (Φ : ℝ → E3 → ℝ) (hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2)) (hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2)) (hstatΦ : ∀ δ : ℝ → E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E3 => δ p.1 p.2) → HasCompactSupport (fun p : ℝ × E3 => δ p.1 p.2) → HasDerivAt (fun ε : ℝ => ∫ p : ℝ × E3, (actDens g ħ m lam ψ (Φ + ε • δ) p.1 p.2 - actDens g ħ m lam ψ Φ p.1 p.2) * sqrtg g p.2) 0 0) (t : ℝ) (x : E3) : lapG g (Φ t) x = lam * (m * Complex.normSq (ψ t x))`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hm : 0 < m)`; `(hlam : 0 < lam)`; `(hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2))`; `(hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2))`
- Dependencies: `actDens`, `det_contDiff`, `div_wgrad`, `eq_zero_of_test_st`, `gradG`, `gradG_add_smul`, `gradG_sqrtg`, `gradG_symm`, `lapG`, `pdx`, `slice_fderiv`, `sqrtg`, `wgrad`, `wgrad_st_contDiff`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D31 (C^∞ test functions on ℝ × E3). Otherwise as the contract; finite propagation stays general relativity's premise (P-L3-RET), as AB L169 is edited.

**`GUT.OverlapCurved.slice_contDiff`** — helper (mathematics, not a claim); class -
- Statement: `{F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} (G : ℝ × E3 → F) (hG : ContDiff ℝ n G) (t : ℝ) : ContDiff ℝ n (fun y => G (t, y))`
- Hypotheses: `(hG : ContDiff ℝ n G)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.dx_re_im`** — helper (mathematics, not a claim); class -
- Statement: `(u : E3 → ℂ) (y : E3) (hu : DifferentiableAt ℝ u y) (j : Fin 3) : dx u j y = (pdx (fun y => (u y).re) j y : ℂ) + Complex.I * (pdx (fun y => (u y).im) j y : ℂ)`
- Hypotheses: `(hu : DifferentiableAt ℝ u y)`
- Dependencies: `pdx`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_7_1`** — AB-7-1 (AB L115–119); class B
- Statement: `(g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ħ m : ℝ) (hm : 0 < m) (hħ : ħ ≠ 0) (Φ : ℝ → E3 → ℝ) (ψ : ℝ → E3 → ℂ) (hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2)) (hS : ∀ t x, Complex.I * ħ * deriv (fun s => ψ s x) t = -(ħ ^ 2 / (2 * m)) * lapGC g (ψ t) x + m * Φ t x * ψ t x) : let J := fun (t : ℝ) (i : Fin 3) (y : E3) => sqrtg g y * ∑ j, (g.γ y)⁻¹ i j * (ħ / m * ((starRingEnd ℂ) (ψ t y) * dx (ψ t) j y).im) (∀ t x, deriv (fun s => Complex.normSq (ψ s x)) t + (sqrtg g x)⁻¹ * ∑ i, pdx (J t i) i x = 0) ∧ ((∀ t, ∫ x, ∑ i, pdx (J t i) i x = 0) → (∀ t, Integrable (fun x => ∑ i, pdx (J t i) i x)) → (∃ D : E3 → ℝ, Integrable D ∧ ∀ t x, |deriv (fun s => Complex.normSq (ψ s x)) t * sqrtg g x| ≤ D x) → ∀ t, HasDerivAt (fun s => ∫ x, Complex.normSq (ψ s x) * sqrtg g x) 0 t)`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hm : 0 < m)`; `(hħ : ħ ≠ 0)`; `(hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2))`
- Dependencies: `SpatialMetric`, `det_contDiff`, `div_wgrad`, `dx_re_im`, `gradG_sqrtg`, `gradG_symm`, `lapG`, `lapGC`, `pdx`, `slice_contDiff`, `sqrtg`, `wgrad`, `wgrad_contDiffAt`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D33. Added the hypothesis ħ ≠ 0: at ħ = 0 the contract's signature is false (ψ = t, Φ = 0 satisfies the equation with ∂_tρ ≠ 0, J = 0). An uncovered case of the signature; the source has ħ > 0.

**`GUT.OverlapCurved.pdx_mul'`** — helper (mathematics, not a claim); class -
- Statement: `(f h : E3 → ℝ) (y : E3) (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) (j : Fin 3) : pdx (fun y => f y * h y) j y = f y * pdx h j y + h y * pdx f j y`
- Hypotheses: `(hf : DifferentiableAt ℝ f y)`; `(hh : DifferentiableAt ℝ h y)`
- Dependencies: `pdx`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.pdx_comp'`** — helper (mathematics, not a claim); class -
- Statement: `(F : ℝ → ℝ) (u : E3 → ℝ) (y : E3) (hF : DifferentiableAt ℝ F (u y)) (hu : DifferentiableAt ℝ u y) (j : Fin 3) : pdx (fun y => F (u y)) j y = deriv F (u y) * pdx u j y`
- Hypotheses: `(hF : DifferentiableAt ℝ F (u y))`; `(hu : DifferentiableAt ℝ u y)`
- Dependencies: `pdx`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.wgrad_mul`** — helper (mathematics, not a claim); class -
- Statement: `(f h : E3 → ℝ) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (i : Fin 3) : wgrad g (fun y => f y * h y) i = fun y => f y * wgrad g h i y + h y * wgrad g f i y`
- Hypotheses: `(hf : Differentiable ℝ f)`; `(hh : Differentiable ℝ h)`
- Dependencies: `wgrad`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.wgrad_comp`** — helper (mathematics, not a claim); class -
- Statement: `(F : ℝ → ℝ) (u : E3 → ℝ) (hF : Differentiable ℝ F) (hu : Differentiable ℝ u) (i : Fin 3) : wgrad g (fun y => F (u y)) i = fun y => deriv F (u y) * wgrad g u i y`
- Hypotheses: `(hF : Differentiable ℝ F)`; `(hu : Differentiable ℝ u)`
- Dependencies: `wgrad`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.gradG_comp_right`** — helper (mathematics, not a claim); class -
- Statement: `(f : E3 → ℝ) (F : ℝ → ℝ) (u : E3 → ℝ) (x : E3) (hF : DifferentiableAt ℝ F (u x)) (hu : DifferentiableAt ℝ u x) : gradG g f (fun y => F (u y)) x = deriv F (u x) * gradG g f u x`
- Hypotheses: `(hF : DifferentiableAt ℝ F (u x))`; `(hu : DifferentiableAt ℝ u x)`
- Dependencies: `gradG`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.lapG_mul`** — helper (mathematics, not a claim); class -
- Statement: `(hpd : ∀ x, (g.γ x).PosDef) (f h : E3 → ℝ) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (x : E3) : lapG g (fun y => f y * h y) x = f x * lapG g h x + h x * lapG g f x + 2 * gradG g f h x`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hf : ContDiff ℝ 2 f)`; `(hh : ContDiff ℝ 2 h)`
- Dependencies: `gradG`, `gradG_sqrtg`, `gradG_symm`, `lapG`, `pdx`, `sqrtg`, `wgrad`, `wgrad_contDiffAt`, `wgrad_mul`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.lapG_comp`** — helper (mathematics, not a claim); class -
- Statement: `(hpd : ∀ x, (g.γ x).PosDef) (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (u : E3 → ℝ) (hu : ContDiff ℝ 2 u) (x : E3) : lapG g (fun y => F (u y)) x = deriv F (u x) * lapG g u x + deriv (deriv F) (u x) * gradG g u u x`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hF : ContDiff ℝ 2 F)`; `(hu : ContDiff ℝ 2 u)`
- Dependencies: `gradG`, `gradG_sqrtg`, `lapG`, `pdx`, `sqrtg`, `wgrad`, `wgrad_comp`, `wgrad_contDiffAt`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.polar_form`** — helper (mathematics, not a claim); class -
- Statement: `(r s ħ : ℝ) : (r : ℂ) * Complex.exp (Complex.I * s / ħ) = ((r * Real.cos (s / ħ) : ℝ) : ℂ) + ((r * Real.sin (s / ħ) : ℝ) : ℂ) * Complex.I`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.OverlapCurved.AB_7_2`** — AB-7-2 (AB L123–125); class B
- Statement: `(g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ħ m : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (Φ : ℝ → E3 → ℝ) (ρ S : ℝ → E3 → ℝ) (hρ : ContDiff ℝ 2 (fun p : ℝ × E3 => ρ p.1 p.2)) (hS2 : ContDiff ℝ 2 (fun p : ℝ × E3 => S p.1 p.2)) (hpos : ∀ t x, 0 < ρ t x) (hS : ∀ t x, Complex.I * ħ * deriv (fun s => (Real.sqrt (ρ s x) : ℂ) * Complex.exp (Complex.I * S s x / ħ)) t = -(ħ ^ 2 / (2 * m)) * lapGC g (fun y => (Real.sqrt (ρ t y) : ℂ) * Complex.exp (Complex.I * S t y / ħ)) x + m * Φ t x * ((Real.sqrt (ρ t x) : ℂ) * Complex.exp (Complex.I * S t x / ħ))) (t : ℝ) (x : E3) : deriv (fun s => S s x) t + gradG g (S t) (S t) x / (2 * m) + m * Φ t x - ħ ^ 2 / (2 * m) * (lapG g (fun y => Real.sqrt (ρ t y)) x / Real.sqrt (ρ t x)) = 0`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hħ : 0 < ħ)`; `(hm : 0 < m)`; `(hρ : ContDiff ℝ 2 (fun p : ℝ × E3 => ρ p.1 p.2))`; `(hS2 : ContDiff ℝ 2 (fun p : ℝ × E3 => S p.1 p.2))`; `(hpos : ∀ t x, 0 < ρ t x)`
- Dependencies: `gradG`, `gradG_comp_right`, `gradG_symm`, `lapG`, `lapGC`, `lapG_comp`, `lapG_mul`, `polar_form`, `slice_contDiff`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D36. As the contract (ħ > 0, ρ > 0 as stated).

**`GUT.OverlapCurved.AB_9_1_phi`** — AB-9-1 (AB L155–159); class B
- Statement: `(g : SpatialMetric) (hpd : ∀ x, (g.γ x).PosDef) (ħ m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) (ψ : ℝ → E3 → ℂ) (Φ : ℝ → E3 → ℝ) (hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2)) (hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2)) (hstatΦ : ∀ δ : ℝ → E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E3 => δ p.1 p.2) → HasCompactSupport (fun p : ℝ × E3 => δ p.1 p.2) → HasDerivAt (fun ε : ℝ => ∫ p : ℝ × E3, (actDens g ħ m lam ψ (Φ + ε • δ) p.1 p.2 - actDens g ħ m lam ψ Φ p.1 p.2) * sqrtg g p.2) 0 0) (hstatψ : ∀ δ : ℝ → E3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E3 => δ p.1 p.2) → HasCompactSupport (fun p : ℝ × E3 => δ p.1 p.2) → HasDerivAt (fun ε : ℝ => ∫ p : ℝ × E3, (actDens g ħ m lam (ψ + ε • δ) Φ p.1 p.2 - actDens g ħ m lam ψ Φ p.1 p.2) * sqrtg g p.2) 0 0) : ∀ t x, lapG g (Φ t) x = lam * (m * Complex.normSq (ψ t x))`
- Hypotheses: `(hpd : ∀ x, (g.γ x).PosDef)`; `(hm : 0 < m)`; `(hlam : 0 < lam)`; `(hψ : ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2))`; `(hΦ : ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2))`
- Dependencies: `AB_9_3`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D32. Only AB-9-1's Φ-conjunct (it is AB_9_3 under AB-9-1's hypotheses); the ψ-conjunct is `OverlapCurvedTargets.AB_9_1_psi_goal`. D31 applies.

### BornExponent (`Gemini/B/BornExponent.lean`, log `reports/logs/B_BornExponent.log`)

**`GUT.BornExponent.finrank_E3`** — helper (mathematics, not a claim); class -
- Statement: `: Module.finrank ℝ E3 = 3`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.nS_pos`** — helper (mathematics, not a claim); class -
- Statement: `(s : ℝ) (hs : 0 < s) (x : E3) : 0 < nS s x`
- Hypotheses: `(hs : 0 < s)`
- Dependencies: `nS`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.gauss3`** — helper (mathematics, not a claim); class -
- Statement: `(b : ℝ) (hb : 0 < b) : ∫ x : E3, Real.exp (-b * ‖x‖ ^ 2) = (π / b) ^ ((3 : ℝ) / 2)`
- Hypotheses: `(hb : 0 < b)`
- Dependencies: `finrank_E3`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.AA_2_2`** — AA-2-2 (AA L53); class A
- Statement: `(κ : ℝ) (hκ : 0 < κ) (W : ℝ → ℝ) (hW : ∀ s₀ > 0, ∀ t ≥ 0, W (sAt κ s₀ t) = W s₀) : ∀ s₁ > 0, ∀ s₂ > 0, W s₁ = W s₂`
- Hypotheses: `(hκ : 0 < κ)`; `(hW : ∀ s₀ > 0, ∀ t ≥ 0, W (sAt κ s₀ t) = W s₀)`
- Dependencies: `sAt`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.AA_2_10`** — AA-2-10 (AA L85–87); class A
- Statement: `(V Vψ Bvol Gr₀ r₀ : ℝ) (hB : 0 < Bvol) (hcons : Vψ = V) (hE7 : Vψ = V + Bvol * (Gr₀ - V * r₀)) : Gr₀ = V * r₀`
- Hypotheses: `(hB : 0 < Bvol)`; `(hcons : Vψ = V)`; `(hE7 : Vψ = V + Bvol * (Gr₀ - V * r₀))`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D14. Conditional on AA-2-9 (C-ML, E-51) through `hcons` (V[ψ₀] = V), as C.5 requires.

**`GUT.BornExponent.AA_2_12`** — AA-2-12 (AA L95–97); class A
- Statement: `(lam q : ℝ) (hl : 0 < lam) (hq : 0 < q) : Matrix.det (lam ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = lam ^ 6 ∧ Real.sqrt (lam ^ 6) = lam ^ 3 ∧ (lam ^ 3 = q ↔ lam = q ^ ((1 : ℝ) / 3)) ∧ (lam = q ^ ((1 : ℝ) / 3) → lam ^ 2 = q ^ ((2 : ℝ) / 3))`
- Hypotheses: `(hl : 0 < lam)`; `(hq : 0 < q)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D17. On the domain q > 0 (E-25, `hq`), as the contract; conditional on AA-2-10 for the meaning of q.

**`GUT.BornExponent.AA_4_1`** — AA-4-1 (AA L131–133); class A
- Statement: `(s₁ s₂ : ℝ) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (x : E3) : nS s₂ ((s₂ / s₁) • x) = (s₁ / s₂) ^ 3 * nS s₁ x`
- Hypotheses: `(h₁ : 0 < s₁)`; `(h₂ : 0 < s₂)`
- Dependencies: `nS`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.AA_1_4_i`** — AA-1-4 (i); class B
- Statement: `(Ω : Set E3) (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (b c : ℝ) (ψ : E3 → ℂ) (hψ : IntegrableOn (fun x => Complex.normSq (ψ x)) Ω) (hn : ∫ x in Ω, Complex.normSq (ψ x) = 1) : ∫ x in Ω, (b + c * Complex.normSq (ψ x)) = b * (volume Ω).toReal + c`
- Hypotheses: `(hΩ : MeasurableSet Ω)`; `(hfin : volume Ω < ⊤)`; `(hn : ∫ x in Ω, Complex.normSq (ψ x) = 1)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D15. AA-1-4 is two theorems, (i) and (ii).

**`GUT.BornExponent.AA_1_4_ii`** — AA-1-4 (ii); class B
- Statement: `(F : ℝ → ℝ) (hF : Measurable F) (hF0 : ∀ A, 0 ≤ F A) (h0 : 0 < F 0) (ψ : E3 → ℂ) (hψ : HasCompactSupport ψ) : ∫⁻ x, ENNReal.ofReal (F ‖ψ x‖) = ⊤`
- Hypotheses: `(hF : Measurable F)`; `(hF0 : ∀ A, 0 ≤ F A)`; `(h0 : 0 < F 0)`; `(hψ : HasCompactSupport ψ)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.AA_2_11`** — AA-2-11 (AA L91–93); class B
- Statement: `(V : ℝ) (hV : 0 < V) (ψ : E3 → ℂ) (B : Set E3) : (∫ x in B, V * Complex.normSq (ψ x)) / V = ∫ x in B, Complex.normSq (ψ x)`
- Hypotheses: `(hV : 0 < V)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D28. As the contract; q = V|ψ|² is AA-2-10's, so the Born rule is DERIVED on AA's premises conditional on AA-2-9 (C.5).

**`GUT.BornExponent.AA_3_2_i`** — AA-3-2 (i); class B
- Statement: `(V : ℝ) (ψ : E3 → ℂ) (h4 : Integrable (fun x => Complex.normSq (ψ x) ^ 2)) (hpos : 0 < ∫ x, Complex.normSq (ψ x) ^ 2) : ∫ x, V * Complex.normSq (ψ x) ^ 2 / ∫ y, Complex.normSq (ψ y) ^ 2 = V`
- Hypotheses: `(hpos : 0 < ∫ x, Complex.normSq (ψ x) ^ 2)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D16. Only part (i) of AA-3-2 is certified; (ii) is a goal in Targets.

**`GUT.BornExponent.AA_3_7`** — AA-3-7 (AA L127); class B
- Statement: `(G : ℝ → ℝ) (hG : ∀ r > 0, DifferentiableAt ℝ G r) (h : ∀ r > 0, G r - r * deriv G r = 0) : ∃ c, ∀ r > 0, G r = c * r`
- Hypotheses: `(hG : ∀ r > 0, DifferentiableAt ℝ G r)`; `(h : ∀ r > 0, G r - r * deriv G r = 0)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.AA_4_2`** — AA-4-2 (AA L135–137); class B
- Statement: `(V s₁ s₂ : ℝ) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (B₁ : Set E3) (hB : MeasurableSet B₁) : ∫ x in (s₂ / s₁) • B₁, V * nS s₂ x = ∫ x in B₁, V * nS s₁ x`
- Hypotheses: `(h₁ : 0 < s₁)`; `(h₂ : 0 < s₂)`; `(hB : MeasurableSet B₁)`
- Dependencies: `AA_4_1`, `finrank_E3`, `nS`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.AA_4_3`** — AA-4-3 (AA L139); class B
- Statement: `(V₁ V₂ s₁ s₂ : ℝ) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (B₁ : Set E3) (hB : MeasurableSet B₁) (hpos : 0 < ∫ x in B₁, nS s₁ x) : (∫ x in (s₂ / s₁) • B₁, V₂ * nS s₂ x) / (∫ x in B₁, V₁ * nS s₁ x) = V₂ / V₁ ∧ (∫ x in (s₂ / s₁) • B₁, V₂ * nS s₂ x) / V₂ = (∫ x in B₁, V₁ * nS s₁ x) / V₁`
- Hypotheses: `(hV₁ : 0 < V₁)`; `(hV₂ : 0 < V₂)`; `(h₁ : 0 < s₁)`; `(h₂ : 0 < s₂)`; `(hB : MeasurableSet B₁)`; `(hpos : 0 < ∫ x in B₁, nS s₁ x)`
- Dependencies: `AA_4_2`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.BornExponent.AA_2_3`** — AA-2-3 (AA L57); class B
- Statement: `(k α : ℝ) (hk : 0 < k) (hα : 0 < α) : ∃ C > 0, (∀ s > 0, ∫ x, k * nS s x ^ (α / 2) = C * s ^ (3 - 3 * α / 2)) ∧ ∀ s₀ > 0, ((∀ s ≥ s₀, ∫ x, k * nS s x ^ (α / 2) = ∫ x, k * nS s₀ x ^ (α / 2)) ↔ α = 2)`
- Hypotheses: `(hk : 0 < k)`; `(hα : 0 < α)`
- Dependencies: `gauss3`, `nS`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

### Coverage (`Gemini/B/Coverage.lean`, log `reports/logs/B_Coverage.log`)

**`GUT.Coverage.ip_add_left`** — helper (mathematics, not a claim); class -
- Statement: `(x y z : ι → ℂ) : ip (x + y) z = ip x z + ip y z`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_add_right`** — helper (mathematics, not a claim); class -
- Statement: `(x y z : ι → ℂ) : ip x (y + z) = ip x y + ip x z`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_sub_right`** — helper (mathematics, not a claim); class -
- Statement: `(x y z : ι → ℂ) : ip x (y - z) = ip x y - ip x z`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_smul_left`** — helper (mathematics, not a claim); class -
- Statement: `(c : ℂ) (x y : ι → ℂ) : ip (c • x) y = (starRingEnd ℂ) c * ip x y`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_smul_right`** — helper (mathematics, not a claim); class -
- Statement: `(c : ℂ) (x y : ι → ℂ) : ip x (c • y) = c * ip x y`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_zero_right`** — helper (mathematics, not a claim); class -
- Statement: `(x : ι → ℂ) : ip x 0 = 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_neg_right`** — helper (mathematics, not a claim); class -
- Statement: `(x y : ι → ℂ) : ip x (-y) = -ip x y`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_self`** — helper (mathematics, not a claim); class -
- Statement: `(x : ι → ℂ) : ip x x = ((∑ a, Complex.normSq (x a) : ℝ) : ℂ)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_single_left`** — helper (mathematics, not a claim); class -
- Statement: `[DecidableEq ι] (a : ι) (w : ι → ℂ) : ip (Pi.single a 1) w = w a`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_single_single`** — helper (mathematics, not a claim); class -
- Statement: `[DecidableEq ι] (a b : ι) : ip (Pi.single a (1 : ℂ)) (Pi.single b 1) = if a = b then 1 else 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip_single_left`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_herm`** — helper (mathematics, not a claim); class -
- Statement: `{m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) (b₁ b₂ : Fin m → ℂ) : ip b₂ (K *ᵥ b₁) = (starRingEnd ℂ) (ip b₁ (K *ᵥ b₂))`
- Hypotheses: `(hK : K.IsHermitian)`
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.Hw_line`** — helper (mathematics, not a claim); class -
- Statement: `{m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b v : Fin m → ℂ) (t : ℝ) : Hw K (b + (t : ℂ) • v) = Hw K b + (t : ℂ) * (ip v (K *ᵥ b) + ip b (K *ᵥ v)) + (t : ℂ) ^ 2 * ip v (K *ᵥ v)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `Hw`, `ip_add_left`, `ip_add_right`, `ip_smul_left`, `ip_smul_right`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.deriv_Hw_line`** — helper (mathematics, not a claim); class -
- Statement: `{m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b v : Fin m → ℂ) : deriv (fun t : ℝ => Hw K (b + (t : ℂ) • v)) 0 = ip v (K *ᵥ b) + ip b (K *ᵥ v)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `Hw`, `Hw_line`, `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_2_2`** — AF-2-2 (AF L63, L218); class A
- Statement: `{V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W) (ψ₁ ψ₂ : V) (h₁ : L ψ₁ = 0) (h₂ : L ψ₂ = 0) (α β : ℂ) : L (α • ψ₁ + β • ψ₂) = 0`
- Hypotheses: `(h₁ : L ψ₁ = 0)`; `(h₂ : L ψ₂ = 0)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_4_1`** — AF-4-1 (AF L136–148); class A
- Statement: `{m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b : Fin m → ℂ) (a : Fin m) : (1 / 2 : ℂ) * (deriv (fun t : ℝ => Hw K (b + (t : ℂ) • Pi.single a 1)) 0 + Complex.I * deriv (fun t : ℝ => Hw K (b + (t : ℂ) • Pi.single a Complex.I)) 0) = (K *ᵥ b) a`
- Hypotheses: none beyond the typed arguments
- Dependencies: `deriv_Hw_line`, `ip_single_left`, `ip_smul_left`, `ip_smul_right`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_4_3`** — AF-4-3 (AF L161–168); class A
- Statement: `{m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) (α β : ℂ) (b₁ b₂ : Fin m → ℂ) : (Hw K (α • b₁ + β • b₂)).re = Complex.normSq α * (Hw K b₁).re + Complex.normSq β * (Hw K b₂).re + 2 * ((starRingEnd ℂ) α * β * ip b₁ (K *ᵥ b₂)).re`
- Hypotheses: `(hK : K.IsHermitian)`
- Dependencies: `Hw`, `ip`, `ip_add_left`, `ip_add_right`, `ip_herm`, `ip_smul_left`, `ip_smul_right`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_4_4`** — AF-4-4 (AF L171–183); class A
- Statement: `{m : ℕ} (E' : Matrix (Fin m) (Fin m) ℂ) (hE : E'.IsHermitian) (ε : ℝ) (α β : ℂ) (b₁ b₂ : Fin m → ℂ) : ε * (Hw E' (α • b₁ + β • b₂)).re = Complex.normSq α * (ε * (Hw E' b₁).re) + Complex.normSq β * (ε * (Hw E' b₂).re) + 2 * ε * ((starRingEnd ℂ) α * β * ip b₁ (E' *ᵥ b₂)).re`
- Hypotheses: `(hE : E'.IsHermitian)`
- Dependencies: `AF_4_3`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_5_1`** — AF-5-1 (AF L184–206); class A
- Statement: `{V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ} (Ξ : Fin m → V) (Kl : V →ₗ[ℂ] V) (Km : Matrix (Fin m) (Fin m) ℂ) (hK : ∀ a, Kl (Ξ a) = ∑ d, Km d a • Ξ d) (c : Fin m → ℂ) : Kl (∑ a, c a • Ξ a) = ∑ d, (∑ a, Km d a * c a) • Ξ d`
- Hypotheses: `(hK : ∀ a, Kl (Ξ a) = ∑ d, Km d a • Ξ d)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_5_1_entangling`** — AF-5-1; class A
- Statement: `: ∃ (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (u v : Fin 2 → ℂ), ¬ ∃ u' v' : Fin 2 → ℂ, ∀ i j, (K *ᵥ fun p => u p.1 * v p.2) (i, j) = u' i * v' j`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_7_3_totals`** — AF-7-3 (AF L317–320); class A
- Statement: `(σ : ℝ) (hσ : 0 < σ) (X : E3) (hX : X ≠ 0) : pσ σ ≠ (fun x => pσ σ (x - X)) ∧ ∫ x, pσ σ x = ∫ x, pσ σ (x - X)`
- Hypotheses: `(hσ : 0 < σ)`; `(hX : X ≠ 0)`
- Dependencies: `pσ`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_two`** — helper (mathematics, not a claim); class -
- Statement: `{m : ℕ} (Em : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) (hab : a ≠ b) (x y : ℂ) : ip (x • Pi.single a 1 + y • Pi.single b 1) (x • Pi.single a 1 + y • Pi.single b 1) = (starRingEnd ℂ) x * x + (starRingEnd ℂ) y * y ∧ ip (x • Pi.single a 1 + y • Pi.single b 1) (Em *ᵥ (x • Pi.single a 1 + y • Pi.single b 1)) = (starRingEnd ℂ) x * x * Em a a + (starRingEnd ℂ) x * y * Em a b + (starRingEnd ℂ) y * x * Em b a + (starRingEnd ℂ) y * y * Em b b`
- Hypotheses: `(hab : a ≠ b)`
- Dependencies: `ip`, `ip_add_left`, `ip_add_right`, `ip_single_left`, `ip_single_single`, `ip_smul_left`, `ip_smul_right`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_7_4`** — AF-7-4 (AF L321–340); class A
- Statement: `{m : ℕ} (Em : Matrix (Fin m) (Fin m) ℂ) (hE : Em.IsHermitian) (E₀ : ℝ) : (∀ c : Fin m → ℂ, ip c c = 1 → ip c (Em *ᵥ c) = E₀) ↔ Em = (E₀ : ℂ) • 1`
- Hypotheses: `(hE : Em.IsHermitian)`
- Dependencies: `ip_single_left`, `ip_single_single`, `ip_smul_right`, `ip_two`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_7_4_diag`** — AF-7-4; class A
- Statement: `: ∃ Em : Matrix (Fin 2) (Fin 2) ℂ, Em.IsHermitian ∧ Em 0 0 = Em 1 1 ∧ ∃ c : Fin 2 → ℂ, ip c c = 1 ∧ ip c (Em *ᵥ c) ≠ Em 0 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_7_5`** — AF-7-5 (AF L341–351); class A
- Statement: `(κ : ℝ) (Δ : (E3 → ℝ) →ₗ[ℝ] (E3 → ℝ)) (h1 : Δ (fun _ => 1) = 0) (eA eB uA uB : E3 → ℝ) (hA : Δ uA = fun x => 2 * π * κ * eA x * uA x) (hB : Δ uB = fun x => 2 * π * κ * eB x * uB x) (x : E3) : Δ (uA + uB - fun _ => 1) x - 2 * π * κ * (eA x + eB x) * (uA x + uB x - 1) = 2 * π * κ * (eA x * (1 - uB x) + eB x * (1 - uA x))`
- Hypotheses: `(h1 : Δ (fun _ => 1) = 0)`; `(hA : Δ uA = fun x => 2 * π * κ * eA x * uA x)`; `(hB : Δ uB = fun x => 2 * π * κ * eB x * uB x)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_7_7`** — AF-7-7 (AF L354–369); class A
- Statement: `(κ : ℝ) (Δ : (E3 → ℝ) →ₗ[ℝ] (E3 → ℝ)) (h1 : Δ (fun _ => 1) = 0) (eA eB uA uB uAB : E3 → ℝ) (hA : Δ uA = fun x => 2 * π * κ * eA x * uA x) (hB : Δ uB = fun x => 2 * π * κ * eB x * uB x) (hAB : Δ uAB = fun x => 2 * π * κ * (eA x + eB x) * uAB x) (hinf : Tendsto uA (cocompact E3) (𝓝 1) ∧ Tendsto uB (cocompact E3) (𝓝 1) ∧ Tendsto uAB (cocompact E3) (𝓝 1)) : (∀ x, Δ (uAB - (uA + uB - fun _ => 1)) x - 2 * π * κ * (eA x + eB x) * (uAB x - (uA x + uB x - 1)) = -(2 * π * κ * (eA x * (1 - uB x) + eB x * (1 - uA x)))) ∧ Tendsto (fun x => uAB x - (uA x + uB x - 1)) (cocompact E3) (𝓝 0)`
- Hypotheses: `(h1 : Δ (fun _ => 1) = 0)`; `(hA : Δ uA = fun x => 2 * π * κ * eA x * uA x)`; `(hB : Δ uB = fun x => 2 * π * κ * eB x * uB x)`; `(hAB : Δ uAB = fun x => 2 * π * κ * (eA x + eB x) * uAB x)`; `(hinf : Tendsto uA (cocompact E3) (𝓝 1) ∧ Tendsto uB (cocompact E3) (𝓝 1) ∧ Tendsto uAB (cocompact E3) (𝓝 1))`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_7_7_eq39`** — AF-7-7; class A
- Statement: `{V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (Ls L₁ L₂ : V →ₗ[ℂ] W) (ψ₁ ψ₂ : V) (h₁ : L₁ ψ₁ = 0) (h₂ : L₂ ψ₂ = 0) (α β : ℂ) : Ls (α • ψ₁ + β • ψ₂) = α • (Ls - L₁) ψ₁ + β • (Ls - L₂) ψ₂`
- Hypotheses: `(h₁ : L₁ ψ₁ = 0)`; `(h₂ : L₂ ψ₂ = 0)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_8_1`** — AF-8-1 (AF L370–377); class A
- Statement: `{ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) (hc : ip c c = 1) (I : Finset ι) (hw : 0 < ∑ a ∈ I, Complex.normSq (c a)) : let w := ∑ a ∈ I, Complex.normSq (c a) let c' : ι → ℂ := fun a => if a ∈ I then c a / (Real.sqrt w : ℂ) else 0 ip c' c' = 1 ∧ (∀ a, c a = 0 → c' a = 0) ∧ ∀ a ∈ I, ∀ b ∈ I, c' a * c b = c a * c' b`
- Hypotheses: `(hc : ip c c = 1)`; `(hw : 0 < ∑ a ∈ I, Complex.normSq (c a))`
- Dependencies: `ip_self`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_8_4`** — AF-8-4 (AF L389); class A
- Statement: `{ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) : (∀ (c₁ c₂ : ι → ℂ) (α β : ℂ), (fun a => if a ∈ I then (α • c₁ + β • c₂) a else 0) = α • (fun a => if a ∈ I then c₁ a else 0) + β • (fun a => if a ∈ I then c₂ a else 0)) ∧ (fun a : Fin 1 => ((1 : ℂ) + 1) / (Real.sqrt (Complex.normSq ((1 : ℂ) + 1)) : ℂ)) ≠ (fun a : Fin 1 => (1 : ℂ) / (Real.sqrt (Complex.normSq (1 : ℂ)) : ℂ) + 1 / (Real.sqrt (Complex.normSq (1 : ℂ)) : ℂ))`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_11_4`** — AF-11-4 (AF L486–498); class A
- Statement: `: let g : Polynomial ℝ := (1 - Polynomial.X ^ 2) ^ 2 * (1 + 3 * Polynomial.X ^ 2) g.eval 0 = 1 ∧ (Polynomial.derivative g).eval 0 = 0 ∧ g.eval 1 = 0 ∧ g.eval (-1) = 0 ∧ (Polynomial.derivative g).eval 1 = 0 ∧ (Polynomial.derivative g).eval (-1) = 0 ∧ (Polynomial.derivative (Polynomial.derivative g)).eval 1 = 32 ∧ (Polynomial.derivative (Polynomial.derivative g)).eval (-1) = 32`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_12_2`** — AF-12-2 (AF L510–525); class A
- Statement: `(Γc J : ℝ) (hJ : 0 < J) (nv S₁ L Ldot S₁dot ndot : Fin 3 → ℝ) (hS : S₁dot = -Γc • crossProduct nv S₁) (hL : Ldot = Γc • crossProduct nv S₁) (hn : ndot = crossProduct ((1 / J) • L) nv) : S₁dot + Ldot = 0 ∧ -Γc * (ndot ⬝ᵥ S₁ + nv ⬝ᵥ S₁dot) = -Γc * (ndot ⬝ᵥ S₁) ∧ (L ⬝ᵥ Ldot) / J = Γc * (ndot ⬝ᵥ S₁) ∧ -Γc * (ndot ⬝ᵥ S₁ + nv ⬝ᵥ S₁dot) + (L ⬝ᵥ Ldot) / J = 0`
- Hypotheses: `(hJ : 0 < J)`; `(hS : S₁dot = -Γc • crossProduct nv S₁)`; `(hL : Ldot = Γc • crossProduct nv S₁)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_12_6`** — AF-12-6 (AF L560–577); class A
- Statement: `{m : ℕ} (Keff : Matrix (Fin m) (Fin m) ℂ) (α β : ℂ) (c₁ c₂ : Fin m → ℂ) : Keff *ᵥ (α • c₁ + β • c₂) - α • (Keff *ᵥ c₁) - β • (Keff *ᵥ c₂) = 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_12_7`** — AF-12-7 (AF L579–600); class A
- Statement: `{H ρa ρb : Type*} (Rj : H → ρa) (Cj : ρa → ρb) (hs : H) : {h | Rj h = Rj hs} ⊆ {h | (Cj ∘ Rj) h = (Cj ∘ Rj) hs} ∧ ({h | Rj h = Rj hs} ⊂ {h | (Cj ∘ Rj) h = (Cj ∘ Rj) hs} ↔ ∃ h, Rj h ≠ Rj hs ∧ Cj (Rj h) = Cj (Rj hs))`
- Hypotheses: `(hs : H)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_12_9`** — AF-12-9 (AF L618–624); class A
- Statement: `{m : ℕ} (a A : Fin m → ℂ) : Complex.normSq (∑ h, a h * A h) = ∑ h, Complex.normSq (a h * A h) + 2 * (∑ h, ∑ k, if h < k then (starRingEnd ℂ) (a h) * a k * (starRingEnd ℂ) (A h) * A k else 0).re`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_12_10`** — AF-12-10 (AF L627–633); class A
- Statement: `{m : ℕ} (κ : ℝ) (w e u : Fin m → ℝ) (hw : ∑ h, w h = 1) : ∑ h, w h * (2 * π * κ * e h * u h) = 2 * π * κ * ((∑ h, w h * e h) * (∑ h, w h * u h) + ∑ h, w h * (e h - ∑ h', w h' * e h') * (u h - ∑ h', w h' * u h'))`
- Hypotheses: `(hw : ∑ h, w h = 1)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_13_3`** — AF-13-3 (AF L672–706); class A
- Statement: `(J Erest ER Bm Ewm Ewp Mb νb Mr ar qbm pbm σs : ℝ) (hJ : 0 < J) (hMb : 0 < Mb) (hνb : 0 < νb) (hMr : 0 < Mr) (har : 0 < ar) (Lm ΔJ Jwm : Fin 3 → ℝ) (hBm : Bm = pbm ^ 2 / (2 * Mb) + 1 / 2 * Mb * νb ^ 2 * qbm ^ 2) (hBpos : 0 < Bm) (hσ : σs = 1 ∨ σs = -1) : let Lp := Lm - ΔJ let Δσ := Ewp - Ewm - (Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J) let Bp := Bm + ER - Δσ let Hr := fun r pr : ℝ => pr ^ 2 / (2 * Mr) + ER * (1 - (r / ar) ^ 2) ^ 2 * (1 + 3 * (r / ar) ^ 2) (0 < Bp → (Real.sqrt (Bp / Bm) * pbm) ^ 2 / (2 * Mb) + 1 / 2 * Mb * νb ^ 2 * (Real.sqrt (Bp / Bm) * qbm) ^ 2 = Bp) ∧ (Lp ⬝ᵥ Lp) / (2 * J) - (Lm ⬝ᵥ Lm) / (2 * J) = -(Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J) ∧ Erest + Ewp + (Lp ⬝ᵥ Lp) / (2 * J) + Bp + Hr (σs * ar) 0 = Erest + Ewm + (Lm ⬝ᵥ Lm) / (2 * J) + Bm + Hr 0 0 ∧ (Jwm + ΔJ) + Lp = Jwm + Lm`
- Hypotheses: `(hJ : 0 < J)`; `(hMb : 0 < Mb)`; `(hνb : 0 < νb)`; `(hMr : 0 < Mr)`; `(har : 0 < ar)`; `(hBm : Bm = pbm ^ 2 / (2 * Mb) + 1 / 2 * Mb * νb ^ 2 * qbm ^ 2)`; `(hBpos : 0 < Bm)`; `(hσ : σs = 1 ∨ σs = -1)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.dot_le_sqrt`** — helper (mathematics, not a claim); class -
- Statement: `(a b : Fin 3 → ℝ) : |a ⬝ᵥ b| ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b)`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_13_4`** — AF-13-4 (AF L707–723); class A
- Statement: `(q Ω Γc J Jmax Cn ER Bm Ewm Ewp : ℝ) (hJ : 0 < J) (hq : 0 < q) (hΓ : 0 < Γc) (hJmax : 0 ≤ Jmax) (Lm ΔJ : Fin 3 → ℝ) (hEm : q * Ω - Γc * q / 2 ≤ Ewm ∧ Ewm ≤ q * Ω + Γc * q / 2) (hEp : q * Ω - Γc * q / 2 ≤ Ewp ∧ Ewp ≤ q * Ω + Γc * q / 2) (hΔJ : Real.sqrt (ΔJ ⬝ᵥ ΔJ) ≤ 2 * Jmax) (hL : Real.sqrt (Lm ⬝ᵥ Lm) ≤ Cn + Jmax) (hprep : 0 < Bm ∧ Γc * q + (2 * (Cn + Jmax) * Jmax + 2 * Jmax ^ 2) / J < Bm + ER) : Ewp - Ewm - (Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J) ≤ Γc * q + (2 * (Cn + Jmax) * Jmax + 2 * Jmax ^ 2) / J ∧ 0 < Bm + ER - (Ewp - Ewm - (Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J))`
- Hypotheses: `(hJ : 0 < J)`; `(hq : 0 < q)`; `(hΓ : 0 < Γc)`; `(hJmax : 0 ≤ Jmax)`; `(hEm : q * Ω - Γc * q / 2 ≤ Ewm ∧ Ewm ≤ q * Ω + Γc * q / 2)`; `(hEp : q * Ω - Γc * q / 2 ≤ Ewp ∧ Ewp ≤ q * Ω + Γc * q / 2)`; `(hΔJ : Real.sqrt (ΔJ ⬝ᵥ ΔJ) ≤ 2 * Jmax)`; `(hL : Real.sqrt (Lm ⬝ᵥ Lm) ≤ Cn + Jmax)`
- Dependencies: `dot_le_sqrt`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_15_3`** — AF-15-3 (AF L810–822); class A
- Statement: `(Erest q Ω Γc Bs ER d : ℝ) : Erest + (q * Ω - Γc * (q / 2 * d)) + 0 + (Bs + Γc * q / 2 * d) + ER = Erest + q * Ω + Bs + ER`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_15_4`** — AF-15-4 (AF L825–837); class A
- Statement: `(q Ω Γc Bs ER ss d : ℝ) (hq : 0 < q) (hΓ : 0 < Γc) (hd : -1 ≤ d ∧ d ≤ 1) (hs : 0 < ss) : ss / (Γc * (9 / 2 * q + q / 2 * d)) = ss / (Γc * q * (9 / 2 + d / 2)) ∧ Bs + Γc * q / 2 * d + ER - ((q * Ω - Γc * (q / 2)) - (q * Ω - Γc * (q / 2 * d))) = Bs + ER + Γc * q / 2 ∧ Bs + Γc * q / 2 * d + ER - ((q * Ω + Γc * (q / 2)) - (q * Ω - Γc * (q / 2 * d))) = Bs + ER - Γc * q / 2`
- Hypotheses: `(hq : 0 < q)`; `(hΓ : 0 < Γc)`; `(hd : -1 ≤ d ∧ d ≤ 1)`; `(hs : 0 < ss)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_15_5`** — AF-15-5 (AF L840–875); class A
- Statement: `: let ε := BData.af_eps let Γc : ℚ := 2 * ε * BData.af_omega / 9 let Ω : ℚ := (1 - ε) * BData.af_omega + BData.af_omega Γc = 1 ∧ (1 - ε) * BData.af_omega = BData.af_omegabar1 ∧ Ω = BData.af_Omega ∧ 1 / (Γc * 1 * (9 / 2 + 0 / 2)) = BData.af_tau ∧ -- before: E_w = qΩ (d = 0), top 0, buffer B*, "record" E_R BData.af_led_wave_before = 1 * Ω - Γc * 1 / 2 * 0 ∧ BData.af_led_buffer_before = BData.af_Bstar ∧ BData.af_led_record_before = BData.af_ER ∧ BData.af_led_Erest_before = BData.af_Erest ∧ -- after +: E_w = qΩ − Γq/2, buffer B* + E_R + Γq/2; after −: qΩ + Γq/2, B* + E_R − Γq/2 BData.af_led_wave_plus = 1 * Ω - Γc * 1 / 2 ∧ BData.af_led_wave_minus = 1 * Ω + Γc * 1 / 2 ∧ BData.af_led_buffer_plus = BData.af_Bstar + BData.af_ER + Γc * 1 / 2 ∧ BData.af_led_buffer_minus = BData.af_Bstar + BData.af_ER - Γc * 1 / 2 ∧ BData.af_led_record_plus = 0 ∧ BData.af_led_record_minus = 0 ∧ BData.af_led_top_before = 0 ∧ BData.af_led_top_plus = 0 ∧ BData.af_led_top_minus = 0 ∧ BData.af_led_Erest_plus = BData.af_Erest ∧ BData.af_led_Erest_minus = BData.af_Erest ∧ BData.af_led_Erest_before + BData.af_led_wave_before + BData.af_led_top_before + BData.af_led_buffer_before + BData.af_led_record_before = BData.af_led_total_before ∧ BData.af_led_Erest_plus + BData.af_led_wave_plus + BData.af_led_top_plus + BData.af_led_buffer_plus + BData.af_led_record_plus = BData.af_led_total_plus ∧ BData.af_led_Erest_minus + BData.af_led_wave_minus + BData.af_led_top_minus + BData.af_led_buffer_minus + BData.af_led_record_minus = BData.af_led_total_minus ∧ BData.af_led_total_before = 471 / 4 ∧ BData.af_led_total_plus = 471 / 4 ∧ BData.af_led_total_minus = 471 / 4 ∧ BData.af_led_angmom_before = 0 ∧ BData.af_led_angmom_plus = 0 ∧ BData.af_led_angmom_minus = 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only; data `BData.af_Bstar`, `BData.af_ER`, `BData.af_Erest`, `BData.af_Omega`, `BData.af_eps`, `BData.af_led_Erest_before`, `BData.af_led_Erest_minus`, `BData.af_led_Erest_plus`, `BData.af_led_angmom_before`, `BData.af_led_angmom_minus`, `BData.af_led_angmom_plus`, `BData.af_led_buffer_before`, `BData.af_led_buffer_minus`, `BData.af_led_buffer_plus`, `BData.af_led_record_before`, `BData.af_led_record_minus`, `BData.af_led_record_plus`, `BData.af_led_top_before`, `BData.af_led_top_minus`, `BData.af_led_top_plus`, `BData.af_led_total_before`, `BData.af_led_total_minus`, `BData.af_led_total_plus`, `BData.af_led_wave_before`, `BData.af_led_wave_minus`, `BData.af_led_wave_plus`, `BData.af_omega`, `BData.af_omegabar1`, `BData.af_tau`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D19. Restated over the generated ledger (AF L840–875): every printed entry, not only the totals, is checked against the derived one.

**`GUT.Coverage.AF_15_5_half`** — AF-15-5; class -
- Statement: `: Complex.normSq ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_14_1`** — AF-14-1 (AF L725–735); class B
- Statement: `(σ : ℝ) (hσ : 0 < σ) : ∫ x : E3, pσ σ x = 1`
- Hypotheses: `(hσ : 0 < σ)`
- Dependencies: `pσ`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.lap3_lincomb`** — helper (mathematics, not a claim); class -
- Statement: `{m : ℕ} (w : Fin m → ℝ) (u : Fin m → E3 → ℝ) (hu : ∀ h, ContDiff ℝ 2 (u h)) (x : E3) : lap3 (fun y => ∑ h, w h * u h y) x = ∑ h, w h * lap3 (u h) x`
- Hypotheses: `(hu : ∀ h, ContDiff ℝ 2 (u h))`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_12_10_pde`** — AF-12-10; class A
- Statement: `{m : ℕ} (κ : ℝ) (w : Fin m → ℝ) (hw : ∑ h, w h = 1) (e u : Fin m → E3 → ℝ) (hu : ∀ h, ContDiff ℝ 2 (u h)) (heq : ∀ h x, lap3 (u h) x = 2 * π * κ * e h x * u h x) (x : E3) : lap3 (fun y => ∑ h, w h * u h y) x = 2 * π * κ * ((∑ h, w h * e h x) * (∑ h, w h * u h x) + ∑ h, w h * (e h x - ∑ h', w h' * e h' x) * (u h x - ∑ h', w h' * u h' x))`
- Hypotheses: `(hw : ∑ h, w h = 1)`; `(hu : ∀ h, ContDiff ℝ 2 (u h))`; `(heq : ∀ h x, lap3 (u h) x = 2 * π * κ * e h x * u h x)`
- Dependencies: `AF_12_10`, `lap3_lincomb`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D27. As the contract; the linearity of the coordinate Laplacian on C² combinations is proved (`lap3_lincomb`).

**`GUT.Coverage.vec3_eq`** — helper (mathematics, not a claim); class -
- Statement: `(a : Fin 3 → Fin 2) (x y z : Fin 2) : a = ![x, y, z] ↔ a 0 = x ∧ a 1 = y ∧ a 2 = z`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.c22_normSq`** — helper (mathematics, not a claim); class -
- Statement: `(a : Fin 3 → Fin 2) : Complex.normSq (c22 a) = (if a = ![0, 0, 0] then (BData.af_w000 : ℝ) else 0) + (if a = ![0, 1, 1] then (BData.af_w011 : ℝ) else 0) + (if a = ![1, 0, 0] then (BData.af_w100 : ℝ) else 0) + (if a = ![1, 1, 1] then (BData.af_w111 : ℝ) else 0)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `c22`, `vec3_eq`; data `BData.af_w000`, `BData.af_w011`, `BData.af_w100`, `BData.af_w111`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_5_4`** — AF-5-4 (AF L219–235); class A
- Statement: `: ip c22 c22 = 1 ∧ (!![c22 ![0, 0, 0], c22 ![0, 1, 1]; c22 ![1, 0, 0], c22 ![1, 1, 1]]).det = (Real.sqrt (BData.af_detRe2 : ℝ) : ℂ) + Complex.I * Real.sqrt (BData.af_detIm2 : ℝ) ∧ ((Real.sqrt (BData.af_detRe2 : ℝ) : ℂ) + Complex.I * Real.sqrt (BData.af_detIm2 : ℝ)) ≠ 0 ∧ ¬ ∃ (u : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ), ∀ a : Fin 3 → Fin 2, c22 a = u (a 0) * v (a 1) (a 2)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `c22`, `c22_normSq`, `ip_self`, `vec3_eq`; data `BData.af_detIm2`, `BData.af_detRe2`, `BData.af_w000`, `BData.af_w011`, `BData.af_w100`, `BData.af_w111`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D20. The array (22) is built from the generated squared moduli (AF L223) and the phases of the same line; det and the selected states (41) likewise (AF L229, L383).

**`GUT.Coverage.AF_8_3`** — AF-8-3 (AF L380–386); class A
- Statement: `: (∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Fin 2 => a 0 = 0), Complex.normSq (c22 a)) = 1 / 2 ∧ (∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Fin 2 => a 0 = 1), Complex.normSq (c22 a)) = 1 / 2 ∧ c22 ![0, 0, 0] / (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt (BData.af_s000 : ℝ) : ℂ) ∧ c22 ![0, 1, 1] / (Real.sqrt (1 / 2) : ℂ) = Complex.I * Real.sqrt (BData.af_s011 : ℝ) ∧ c22 ![1, 0, 0] / (Real.sqrt (1 / 2) : ℂ) = -(Real.sqrt (BData.af_s100 : ℝ) : ℂ) ∧ c22 ![1, 1, 1] / (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt (BData.af_s111 : ℝ) : ℂ) ∧ (∀ s : Fin 2, ¬ ∃ u v : Fin 2 → ℂ, ∀ j k : Fin 2, c22 ![s, j, k] = u j * v k)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `c22`, `c22_normSq`, `vec3_eq`; data `BData.af_s000`, `BData.af_s011`, `BData.af_s100`, `BData.af_s111`, `BData.af_w000`, `BData.af_w011`, `BData.af_w100`, `BData.af_w111`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D20 (as AF_5_4).

**`GUT.Coverage.AF_4_2`** — AF-4-2 (AF L151–160); class B
- Statement: `{Q : Type*} [MeasurableSpace Q] (μΓ : Measure Q) (Kk : Q → Q → ℂ) (Ψ₁ Ψ₂ : Q → ℂ) (α β : ℂ) (q : Q) (h₁ : Integrable (fun q' => Kk q q' * Ψ₁ q') μΓ) (h₂ : Integrable (fun q' => Kk q q' * Ψ₂ q') μΓ) : ∫ q', Kk q q' * (α * Ψ₁ q' + β * Ψ₂ q') ∂μΓ = α * ∫ q', Kk q q' * Ψ₁ q' ∂μΓ + β * ∫ q', Kk q q' * Ψ₂ q' ∂μΓ`
- Hypotheses: `(h₁ : Integrable (fun q' => Kk q q' * Ψ₁ q') μΓ)`; `(h₂ : Integrable (fun q' => Kk q q' * Ψ₂ q') μΓ)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D26. As the contract (the same measure and kernel in all terms is the in-domain condition).

**`GUT.Coverage.AF_12_8`** — AF-12-8 (AF L603–615); class B
- Statement: `{H S : Type*} [MeasurableSpace H] [MeasurableSpace S] (Φ : H → H) (Rout : H → S) (hΦ : Measurable Φ) (hR : Measurable Rout) (μ₁ μ₂ : Measure H) (θ : ENNReal) (hθ : θ ≤ 1) : Measure.map (Rout ∘ Φ) (θ • μ₁ + (1 - θ) • μ₂) = θ • Measure.map (Rout ∘ Φ) μ₁ + (1 - θ) • Measure.map (Rout ∘ Φ) μ₂`
- Hypotheses: `(hΦ : Measurable Φ)`; `(hR : Measurable Rout)`; `(hθ : θ ≤ 1)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D25. As the contract; the hypothesis θ ≤ 1 is not needed.

**`GUT.Coverage.AF_3_3_linear`** — AF-3-3 (AF L119–128); class B
- Statement: `{m : ℕ} (Kt : Matrix (Fin m) (Fin m) ℂ) (α β : ℂ) (b₁ b₂ : Fin m → ℂ) : Kt *ᵥ (α • b₁ + β • b₂) = α • (Kt *ᵥ b₁) + β • (Kt *ᵥ b₂)`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_3_3_compose`** — AF-3-3; class -
- Statement: `{m : ℕ} (K U₁ U₁d U₂ U₂d : Matrix (Fin m) (Fin m) ℂ) (η₁ η₂ : ℝ) (h₁ : IsUnit U₁.det) (h₂ : IsUnit U₂.det) : (η₂ : ℂ) • (U₂ * ((η₁ : ℂ) • (U₁ * K * U₁⁻¹) + Complex.I • (U₁d * U₁⁻¹)) * U₂⁻¹) + Complex.I • (U₂d * U₂⁻¹) = ((η₁ * η₂ : ℝ) : ℂ) • ((U₂ * U₁) * K * (U₂ * U₁)⁻¹) + Complex.I • ((U₂d * U₁ + (η₂ : ℂ) • (U₂ * U₁d)) * (U₂ * U₁)⁻¹)`
- Hypotheses: `(h₁ : IsUnit U₁.det)`; `(h₂ : IsUnit U₂.det)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_15_6`** — AF-15-6 (AF L877; RT AF L938); class A
- Statement: `: let a := ((BData.af_kEs : ℚ) : ℝ) / 2 * Real.sqrt (2 / π) let umin := (1 - 2 * a) / (1 - a) (BData.af_a_digits : ℝ) ≤ a ∧ a < (BData.af_a_digits : ℝ) + 1 / 10 ^ 12 ∧ a < 1 / 2 ∧ (BData.af_umin : ℝ) ≤ umin ∧ umin - (BData.af_umin : ℝ) < (BData.af_tol12 : ℝ) ∧ (BData.af_u_digits8 : ℝ) ≤ umin ∧ (BData.af_Nmin : ℝ) ≤ umin ^ 2 ∧ umin ^ 2 - (BData.af_Nmin : ℝ) < (BData.af_tol12 : ℝ) ∧ (BData.af_Tlow : ℝ) ≤ (BData.af_tau : ℝ) ∧ (BData.af_tau : ℝ) / umin ^ 2 ≤ (BData.af_Thigh : ℝ) ∧ (BData.af_Thigh : ℝ) - (BData.af_tau : ℝ) / umin ^ 2 < (BData.af_tol12 : ℝ)`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only; data `BData.af_Nmin`, `BData.af_Thigh`, `BData.af_Tlow`, `BData.af_a_digits`, `BData.af_kEs`, `BData.af_tau`, `BData.af_tol12`, `BData.af_u_digits8`, `BData.af_umin`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D18. Data generated from AF L877, L938; a = (κE/(2σ))√(2/π) with κE/σ = 0.02; the arithmetic is unconditional, while the meaning of u_min as a lower bound of u is AF-14-5's (conditional on AF-14-3, C-ML E-49).

**`GUT.Coverage.slotAct_add_left`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin n) (k₁ k₂ : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) : slotAct i (k₁ + k₂) c = slotAct i k₁ c + slotAct i k₂ c`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slotAct_smul_left`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin n) (z : ℂ) (k : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) : slotAct i (z • k) c = z • slotAct i k c`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slotAct_sub_left`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin n) (k₁ k₂ : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) : slotAct i (k₁ - k₂) c = slotAct i k₁ c - slotAct i k₂ c`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slotAct_sum_left`** — helper (mathematics, not a claim); class -
- Statement: `{ι : Type*} (s : Finset ι) (i : Fin n) (f : ι → Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) : slotAct i (∑ j ∈ s, f j) c = ∑ j ∈ s, slotAct i (f j) c`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`, `slotAct_add_left`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slotAct_add_right`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin n) (k : Matrix (Fin d) (Fin d) ℂ) (c₁ c₂ : (Fin n → Fin d) → ℂ) : slotAct i k (c₁ + c₂) = slotAct i k c₁ + slotAct i k c₂`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slotAct_smul_right`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin n) (k : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) (c : (Fin n → Fin d) → ℂ) : slotAct i k (z • c) = z • slotAct i k c`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slotAct_one`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin n) (c : (Fin n → Fin d) → ℂ) : slotAct i 1 c = c`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slotAct_mul`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin n) (M N : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) : slotAct i (M * N) c = slotAct i M (slotAct i N c)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slotAct_single`** — helper (mathematics, not a claim); class -
- Statement: `(i : Fin n) (M : Matrix (Fin d) (Fin d) ℂ) (b : Fin n → Fin d) : slotAct i M (Pi.single b 1) = ∑ s, M s (b i) • Pi.single (Function.update b i s) 1`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_11_1`** — AF-11-1 (AF L423–439); class A
- Statement: `{n d : ℕ} (i : Fin n) (k : Matrix (Fin d) (Fin d) ℂ) (a b : Fin n → Fin d) : slotAct i k (Pi.single b 1) a = k (a i) (b i) * ∏ j ∈ Finset.univ.erase i, (if a j = b j then 1 else 0)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `slotAct`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_11_1_two`** — AF-11-1; class A
- Statement: `{n d : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a b : Fin n → Fin d) : slotAct2 i j k (Pi.single b 1) a = k (a i, a j) (b i, b j) * ∏ l ∈ (Finset.univ.erase i).erase j, (if a l = b l then 1 else 0)`
- Hypotheses: `(hij : i ≠ j)`
- Dependencies: `slotAct2`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_sum_right`** — helper (mathematics, not a claim); class -
- Statement: `{ι κ : Type*} [Fintype ι] (s : Finset κ) (x : ι → ℂ) (f : κ → ι → ℂ) : ip x (∑ k ∈ s, f k) = ∑ k ∈ s, ip x (f k)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_11_3`** — AF-11-3 (AF L453–482); class A
- Statement: `{n : ℕ} (hn : 0 < n) (q Ω Γc : ℝ) (nv : Fin 3 → ℝ) (c : (Fin n → Fin 2) → ℂ) (hc : ip c c = 1) : q * (ip c (KR Ω Γc ⟨0, hn⟩ nv c)).re = q * Ω - Γc * ∑ k, nv k * Sread q ⟨0, hn⟩ c k`
- Hypotheses: `(hn : 0 < n)`; `(hc : ip c c = 1)`
- Dependencies: `KR`, `Sread`, `ip_smul_right`, `ip_sub_right`, `ip_sum_right`, `nσ`, `slotAct`, `slotAct_smul_left`, `slotAct_sum_left`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.nσ_explicit`** — helper (mathematics, not a claim); class -
- Statement: `(nv : Fin 3 → ℝ) : nσ nv = !![(nv 2 : ℂ), nv 0 - Complex.I * nv 1; nv 0 + Complex.I * nv 1, -(nv 2 : ℂ)]`
- Hypotheses: none beyond the typed arguments
- Dependencies: `nσ`, `σv`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.nσ_sq`** — helper (mathematics, not a claim); class -
- Statement: `(nv : Fin 3 → ℝ) (hn : ∑ k, nv k ^ 2 = 1) : nσ nv * nσ nv = 1`
- Hypotheses: `(hn : ∑ k, nv k ^ 2 = 1)`
- Dependencies: `nσ_explicit`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.nσ_herm`** — helper (mathematics, not a claim); class -
- Statement: `(nv : Fin 3 → ℝ) : (nσ nv).conjTranspose = nσ nv`
- Hypotheses: none beyond the typed arguments
- Dependencies: `nσ_explicit`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_13_2`** — AF-13-2 (AF L658–671); class A
- Statement: `{n : ℕ} (i₁ : Fin n) (nv : Fin 3 → ℝ) (hn : ∑ k, nv k ^ 2 = 1) (σs : ℝ) (hσ : σs = 1 ∨ σs = -1) : let P := (1 / 2 : ℂ) • (1 + (σs : ℂ) • nσ nv) P * P = P ∧ P.conjTranspose = P ∧ (1 / 2 : ℂ) • (1 + nσ nv) + (1 / 2 : ℂ) • (1 - nσ nv) = 1 ∧ ∀ c : (Fin n → Fin 2) → ℂ, slotAct i₁ (nσ nv) (slotAct i₁ P c) = (σs : ℂ) • slotAct i₁ P c ∧ (slotAct i₁ (nσ nv) c = (σs : ℂ) • c → slotAct i₁ P c = c)`
- Hypotheses: `(hn : ∑ k, nv k ^ 2 = 1)`; `(hσ : σs = 1 ∨ σs = -1)`
- Dependencies: `nσ`, `nσ_herm`, `nσ_sq`, `slotAct_add_left`, `slotAct_mul`, `slotAct_one`, `slotAct_smul_left`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.vec2_eq`** — helper (mathematics, not a claim); class -
- Statement: `(x y z w : Fin 2) : (![x, y] : Fin 2 → Fin 2) = ![z, w] ↔ x = z ∧ y = w`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext]
- Difference from the source wording: none recorded

**`GUT.Coverage.upd2_0`** — helper (mathematics, not a claim); class -
- Statement: `(x y s : Fin 2) : Function.update (![x, y] : Fin 2 → Fin 2) 0 s = ![s, y]`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.upd2_1`** — helper (mathematics, not a claim); class -
- Statement: `(x y s : Fin 2) : Function.update (![x, y] : Fin 2 → Fin 2) 1 s = ![x, s]`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_ket`** — helper (mathematics, not a claim); class -
- Statement: `(a b c e : Fin 2) : ip (ket a b) (ket c e) = if a = c ∧ b = e then 1 else 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip_single_single`, `ket`, `vec2_eq`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.conj_mul_self_re`** — helper (mathematics, not a claim); class -
- Statement: `(z : ℂ) : ((starRingEnd ℂ) z * z).re = Complex.normSq z`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slot0_ket`** — helper (mathematics, not a claim); class -
- Statement: `(M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2) : slotAct 0 M (ket x y) = M 0 x • ket 0 y + M 1 x • ket 1 y`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ket`, `slotAct_single`, `upd2_0`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.slot1_ket`** — helper (mathematics, not a claim); class -
- Statement: `(M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2) : slotAct 1 M (ket x y) = M 0 y • ket x 0 + M 1 y • ket x 1`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ket`, `slotAct_single`, `upd2_1`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_15_1`** — AF-15-1 (AF L792–804); class A
- Statement: `(q : ℝ) (α β : ℂ) (hn : Complex.normSq α + Complex.normSq β = 1) : Sread q 0 (α • ket 0 1 + β • ket 1 0) = ![0, 0, q / 2 * (Complex.normSq α - Complex.normSq β)] ∧ Sread q 1 (α • ket 0 1 + β • ket 1 0) = ![0, 0, -(q / 2 * (Complex.normSq α - Complex.normSq β))] ∧ Sread q 0 (α • ket 0 1 + β • ket 1 0) + Sread q 1 (α • ket 0 1 + β • ket 1 0) = 0 ∧ crossProduct ![0, 0, 1] (Sread q 0 (α • ket 0 1 + β • ket 1 0)) = 0`
- Hypotheses: `(hn : Complex.normSq α + Complex.normSq β = 1)`
- Dependencies: `Sread`, `conj_mul_self_re`, `ip_add_left`, `ip_add_right`, `ip_ket`, `ip_neg_right`, `ip_smul_left`, `ip_smul_right`, `ket`, `slot0_ket`, `slot1_ket`, `slotAct_add_right`, `slotAct_smul_right`, `σv`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_15_4_shares`** — AF-15-4; class A
- Statement: `(q : ℝ) (α β : ℂ) (hn : Complex.normSq α + Complex.normSq β = 1) : (ip (α • ket 0 1 + β • ket 1 0) (slotAct 0 ((1 / 2 : ℂ) • (1 + nσ ![0, 0, 1])) (α • ket 0 1 + β • ket 1 0))).re = Complex.normSq α ∧ (ip (α • ket 0 1 + β • ket 1 0) (slotAct 0 ((1 / 2 : ℂ) • (1 - nσ ![0, 0, 1])) (α • ket 0 1 + β • ket 1 0))).re = Complex.normSq β ∧ Sread q 0 (ket 0 1) + Sread q 1 (ket 0 1) = 0 ∧ Sread q 0 (ket 1 0) + Sread q 1 (ket 1 0) = 0 ∧ (Sread q 0 (ket 0 1) ≠ Sread q 0 (α • ket 0 1 + β • ket 1 0) ∨ Complex.normSq β = 0 ∨ q = 0)`
- Hypotheses: `(hn : Complex.normSq α + Complex.normSq β = 1)`
- Dependencies: `AF_15_1`, `Sread`, `conj_mul_self_re`, `ip_add_left`, `ip_add_right`, `ip_ket`, `ip_neg_right`, `ip_smul_left`, `ip_smul_right`, `ket`, `nσ`, `nσ_explicit`, `slot0_ket`, `slot1_ket`, `slotAct_add_right`, `slotAct_smul_right`, `σv`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D22. Uncovered case found: the contract's last conjunct (S₁ of |+−⟩ ≠ S₁ of c, or |β|² = 0) is false at q = 0, where every readout vanishes; the disjunct q = 0 is added.

**`GUT.Coverage.ip_conj`** — helper (mathematics, not a claim); class -
- Statement: `{ι : Type*} [Fintype ι] (x y : ι → ℂ) : ip x y = (starRingEnd ℂ) (ip y x)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.ip_herm_move`** — helper (mathematics, not a claim); class -
- Statement: `{m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) (x y : Fin m → ℂ) : ip (K *ᵥ x) y = ip x (K *ᵥ y)`
- Hypotheses: `(hK : K.IsHermitian)`
- Dependencies: `ip_conj`, `ip_herm`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.hasDerivAt_ip`** — helper (mathematics, not a claim); class -
- Statement: `{ι : Type*} [Fintype ι] (b₁ b₂ : ℝ → ι → ℂ) (v₁ v₂ : ι → ℂ) (τ : ℝ) (h₁ : HasDerivAt b₁ v₁ τ) (h₂ : HasDerivAt b₂ v₂ τ) : HasDerivAt (fun s => ip (b₁ s) (b₂ s)) (ip v₁ (b₂ τ) + ip (b₁ τ) v₂) τ`
- Hypotheses: `(h₁ : HasDerivAt b₁ v₁ τ)`; `(h₂ : HasDerivAt b₂ v₂ τ)`
- Dependencies: `ip`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.hasDerivAt_mulVec`** — helper (mathematics, not a claim); class -
- Statement: `{m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b : ℝ → Fin m → ℂ) (v : Fin m → ℂ) (τ : ℝ) (h : HasDerivAt b v τ) : HasDerivAt (fun s => K *ᵥ b s) (K *ᵥ v) τ`
- Hypotheses: `(h : HasDerivAt b v τ)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_6_1`** — AF-6-1 (AF L237–247; RT AF L907); class B
- Statement: `{m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) (b₁ b₂ : ℝ → Fin m → ℂ) (h₁ : ∀ τ, HasDerivAt b₁ (-Complex.I • (K *ᵥ b₁ τ)) τ) (h₂ : ∀ τ, HasDerivAt b₂ (-Complex.I • (K *ᵥ b₂ τ)) τ) (τ : ℝ) : HasDerivAt (fun s => ip (b₁ s) (b₁ s)) 0 τ ∧ HasDerivAt (fun s => Hw K (b₁ s)) 0 τ ∧ HasDerivAt (fun s => ip (b₁ s) (K *ᵥ b₂ s)) 0 τ`
- Hypotheses: `(hK : K.IsHermitian)`
- Dependencies: `hasDerivAt_ip`, `hasDerivAt_mulVec`, `ip_herm_move`, `ip_smul_left`, `ip_smul_right`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_13_1_bound`** — AF-13-1 (AF L638–657); class B
- Statement: `(Γc q nS : ℝ) (hΓ : 0 < Γc) (h : |nS| ≤ q / 2) : 4 * Γc * q ≤ Γc * (9 / 2 * q + nS) ∧ Γc * (9 / 2 * q + nS) ≤ 5 * Γc * q`
- Hypotheses: `(hΓ : 0 < Γc)`; `(h : |nS| ≤ q / 2)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_13_1`** — AF-13-1; class B
- Statement: `(Γc q ss : ℝ) (hΓ : 0 < Γc) (hq : 0 < q) (hs : 0 < ss) (W : ℝ → ℝ) (hW : Continuous W) (hb : ∀ τ, 4 * Γc * q ≤ W τ ∧ W τ ≤ 5 * Γc * q) : ∃ τs, 0 < τs ∧ ∫ τ in (0 : ℝ)..τs, W τ = ss ∧ (∀ τ ∈ Ico 0 τs, ∫ s in (0 : ℝ)..τ, W s < ss) ∧ ss / (5 * Γc * q) ≤ τs ∧ τs ≤ ss / (4 * Γc * q)`
- Hypotheses: `(hΓ : 0 < Γc)`; `(hq : 0 < q)`; `(hs : 0 < ss)`; `(hW : Continuous W)`; `(hb : ∀ τ, 4 * Γc * q ≤ W τ ∧ W τ ≤ 5 * Γc * q)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D29. As the contract; W's bounds [4Γq, 5Γq] are AF_13_1_bound's.

**`GUT.Coverage.AF_13_1_clock`** — AF-13-1; class B
- Statement: `(W η τf : ℝ → ℝ) (hη : Continuous η) (hpos : ∀ T, 0 < η T) (hτ : ∀ T, HasDerivAt τf (η T) T) (hτ0 : τf 0 = 0) (hW : Continuous W) (T : ℝ) : ∫ s in (0 : ℝ)..T, η s * W (τf s) = ∫ τ in (0 : ℝ)..τf T, W τ`
- Hypotheses: `(hη : Continuous η)`; `(hpos : ∀ T, 0 < η T)`; `(hτ : ∀ T, HasDerivAt τf (η T) T)`; `(hτ0 : τf 0 = 0)`; `(hW : Continuous W)`
- Dependencies: mathlib only
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_14_7`** — AF-14-7 (AF L764); class B
- Statement: `(σ : ℝ) (hσ : 0 < σ) (X : E3) (N : E3 → ℝ) (hN : ContDiff ℝ 1 N) (hrad : ∀ x y : E3, ‖x - X‖ = ‖y - X‖ → N x = N y) (hint : Integrable (fun x => pσ σ (x - X) * ‖fderiv ℝ N x‖)) : ∫ x, pσ σ (x - X) • gradient N x = 0`
- Hypotheses: `(hσ : 0 < σ)`; `(hN : ContDiff ℝ 1 N)`; `(hrad : ∀ x y : E3, ‖x - X‖ = ‖y - X‖ → N x = N y)`
- Dependencies: `pσ`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D23. The integrability hypothesis `hint` is unused (the reflection argument needs none); (II.16) is used as stated (its derivation is C-MD, AF-12-5).

**`GUT.Coverage.AF_14_7_clock`** — AF-14-7; class B
- Statement: `(σ umin τs : ℝ) (hσ : 0 < σ) (X : E3) (u : E3 → ℝ) (hu : Continuous u) (hlow : ∀ x, umin ≤ u x) (hup : ∀ x, u x ≤ 1) (hmin : 0 < umin) (hτ : 0 < τs) : umin ^ 2 ≤ ∫ x, pσ σ (x - X) * u x ^ 2 ∧ ∫ x, pσ σ (x - X) * u x ^ 2 ≤ 1 ∧ τs ≤ τs / ∫ x, pσ σ (x - X) * u x ^ 2 ∧ τs / ∫ x, pσ σ (x - X) * u x ^ 2 ≤ τs / umin ^ 2`
- Hypotheses: `(hσ : 0 < σ)`; `(hu : Continuous u)`; `(hlow : ∀ x, umin ≤ u x)`; `(hup : ∀ x, u x ≤ 1)`; `(hmin : 0 < umin)`; `(hτ : 0 < τs)`
- Dependencies: `AF_14_1`, `pσ`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D24. As the contract; the bounds u_min ≤ u ≤ 1 are hypotheses (they are AF-14-5's, conditional on AF-14-3).

**`GUT.Coverage.AF_7_2_stmt`** — helper (mathematics, not a claim); class B
- Statement: `: Prop := ∀ (κ : ℝ), 0 < κ → ∀ (e : E3 → ℝ), Continuous e → (∀ x, 0 ≤ e x) → ∀ S₁ S₂ : FG1Geom.Solution κ e, S₁.u = S₂.u`
- Hypotheses: none beyond the typed arguments
- Dependencies: mathlib only
- Result: checked, no error (a Prop, stated; no axiom audit applies)
- Difference from the source wording: none recorded

**`GUT.Coverage.eSrc_cont`** — helper (mathematics, not a claim); class -
- Statement: `{nA : ℕ} (cl σ : ℝ) (E : Fin nA → ℝ) (X P : Fin nA → E3) : Continuous (eSrc cl σ E X P)`
- Hypotheses: none beyond the typed arguments
- Dependencies: `eSrc`, `pσ`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.eSrc_nonneg`** — helper (mathematics, not a claim); class -
- Statement: `{nA : ℕ} (cl σ : ℝ) (E : Fin nA → ℝ) (X P : Fin nA → E3) (x : E3) : 0 ≤ eSrc cl σ E X P x`
- Hypotheses: none beyond the typed arguments
- Dependencies: `eSrc`, `pσ`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

**`GUT.Coverage.AF_7_3`** — AF-7-3 (AF L317–320); class A
- Statement: `(h72 : AF_7_2_stmt) {nA : ℕ} (κ cl σ : ℝ) (hκ : 0 < κ) (hσ : 0 < σ) (E E' : Fin nA → ℝ) (X X' P P' : Fin nA → E3) (hE : E = E') (hX : X = X') (hP : P = P') (S : FG1Geom.Solution κ (eSrc cl σ E X P)) (S' : FG1Geom.Solution κ (eSrc cl σ E' X' P')) : S.u = S'.u`
- Hypotheses: `(h72 : AF_7_2_stmt)`; `(hκ : 0 < κ)`; `(hσ : 0 < σ)`; `(hE : E = E')`; `(hX : X = X')`; `(hP : P = P')`
- Dependencies: `eSrc_cont`, `eSrc_nonneg`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D21. Conditional on AF-7-2 (class B, not completed here) through the explicit hypothesis `h72 : AF_7_2_stmt`.

**`GUT.Coverage.AF_8_5`** — AF-8-5 (AF L392; RT AF L735, L1127); class A
- Statement: `(h72 : AF_7_2_stmt) {nA : ℕ} (κ cl σ : ℝ) (hκ : 0 < κ) (hσ : 0 < σ) (Em Ep : Fin nA → ℝ) (Xm Xp Pm Pp : Fin nA → E3) (hE : Ep = Em) (hX : Xp = Xm) (hP : Pp = Pm) (Sm : FG1Geom.Solution κ (eSrc cl σ Em Xm Pm)) (Sp : FG1Geom.Solution κ (eSrc cl σ Ep Xp Pp)) : eSrc cl σ Ep Xp Pp = eSrc cl σ Em Xm Pm ∧ (fun x => Sp.u x ^ 2) = fun x => Sm.u x ^ 2`
- Hypotheses: `(h72 : AF_7_2_stmt)`; `(hκ : 0 < κ)`; `(hσ : 0 < σ)`; `(hE : Ep = Em)`; `(hX : Xp = Xm)`; `(hP : Pp = Pm)`
- Dependencies: `eSrc_cont`, `eSrc_nonneg`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: D21 (as AF_7_3).

**`GUT.Coverage.AF_15_2`** — AF-15-2 (AF L807–810); class B
- Statement: `(Ω Γc : ℝ) (α β : ℂ) (τ : ℝ) : let c := fun s : ℝ => (Complex.exp (-Complex.I * Ω * s) * (α * Complex.exp (Complex.I * Γc * s / 2))) • ket 0 1 + (Complex.exp (-Complex.I * Ω * s) * (β * Complex.exp (-Complex.I * Γc * s / 2))) • ket 1 0 HasDerivAt c (-Complex.I • KR Ω Γc 0 ![0, 0, 1] (c τ)) τ ∧ c 0 = α • ket 0 1 + β • ket 1 0`
- Hypotheses: none beyond the typed arguments
- Dependencies: `KR`, `ket`, `nσ`, `nσ_explicit`, `slot0_ket`, `slotAct_add_right`, `slotAct_smul_right`
- Result: checked, no error; #print axioms: [propext, Classical.choice, Quot.sound]
- Difference from the source wording: none recorded

## Part B · Updated coverage table of agent B's share (183 claims)

V = verified (certified); V-c = verified conditional on the named claim; G = not completed in this run, goal in
`Gemini/B/Targets.lean` or the contract signature named in Part C; C-ML / C-MD = blocked (E-48 … E-55 / E-44);
D = non-formal, listed only.

| Module | V | V-c | G | C-ML | C-MD | D |
|---|---|---|---|---|---|---|
| C2 (27) | C2-R5-1, R6-2, R7-1, R7-2, R7-4, R8-1, R8-2, R8-3, R9-1, R11-1 | — | C2-1-2, R3-1, R4-3 | C2-A02, R2-1, R2-2, R4-1, R4-2, R4-4, R6-1, R7-3 (E-48) | — | C2-1-1, 1-3, R1-1, R2-3, R10-1, R11-2 |
| AA (27) | AA-1-4, 2-2, 2-3, 2-11, 2-12, 3-7, 4-1, 4-2, 4-3 | AA-2-10 (on AA-2-9) | AA-1-2, 2-1, 2-4, 2-5, 2-6, 2-7, 2-8, 3-1, 3-2 (i is V), 3-3, 3-4, 3-5, 3-6 | AA-1-1, 1-3, 2-9 (E-51) | — | AA-4-4 |
| AB (31) | AB-1-1, 1-2, 4-2, 5-1, 5-2, 6-1, 6-2, 6-3, 6-4, 7-1, 7-2, 7-4, 8-1, 8-2, 8-3, 9-2, 9-3, 9-4, 11-2, 11-3 | — | AB-9-1 (its Φ-conjunct is V: `AB_9_1_phi`; the ψ-conjunct is `AB_9_1_psi_goal`) | AB-2-1, 4-1 (E-48, E-50), 5-4 (E-49; its double-integral step is V), 5-5 (E-49), 7-3 (E-48) | — | AB-0-1, 1-3, 5-3, 10-1, 11-1 |
| AE (16) | AE-3-2, 3-3, 3-4, 4-2, 4-3 (computed; printed refuted), 5-1, 5-2, 5-3, 5-4 (computed; printed refuted), 8-1 | — | AE-3-1, 4-1 | AE-6-2 (E-54, UD E-37; its algebra is V) | — | AE-1-1, 6-1, 7-1 |
| AF (82) | AF-2-2, 3-3, 4-1, 4-2, 4-3, 4-4, 5-1, 5-4, 6-1, 7-4, 7-5, 7-7, 8-1, 8-3, 8-4, 11-1, 11-3, 11-4, 12-2, 12-6, 12-7, 12-8, 12-9, 12-10, 13-1, 13-2, 13-3, 13-4, 14-1, 14-7, 15-1, 15-2, 15-3, 15-4, 15-5, 15-6 | AF-7-3, AF-8-5 (on AF-7-2) | AF-12-3 (A); AF-2-1, 2-3, 2-4, 3-1, 3-2, 5-2, 6-2, 6-3, 7-2, 7-6, 11-2, 12-1, 12-4, 14-4, 14-5, A-1, A-2, E4-1 | AF-14-2, 14-3, 14-6 (E-49) | AF-8-2, 12-5, 14-9, E9-1 (E-44) | AF-0-1, 1-1, 2-5, 3-4, 5-3, 6-4, 7-1, 9-1, 10-1, 14-8, 15-7, 16-1, B-1, C-1, D-1, E1-1, E7-1, E8-1 |

Totals: V 85 + V-c 3 = 88 (AF-14-7's clock part also takes AF-14-5's bounds as hypotheses); G 38; C-ML 20;
C-MD 4; D 33. Differences between formal statements and source wording recorded in Part A: 36 (D1 … D36).

**Predicted failures in these modules (E.1), decided in Lean.** E-13 (AE-4-3): `AE_4_3_computed` (T_form = −T_disp)
and `AE_4_3_as_printed_fails` proved; the printed relation is refuted (`AE_4_3_as_printed_false`); AE-5-1 … AE-5-3 and
AE-8-1 are certified for the displayed T, as the contract says. E-14 (AE-5-4): rank M ≤ 2 proved
(`AE_5_4_computed`), the printed rank-4 statement refuted. E-15 (AB-11-3): the values agree with GM/r² to relative
2·10⁻¹⁰ (`AB_11_3`), and the column label fails (`AB_11_3_label_as_printed_fails`). Each closes as an algebraic
failure under the stopping rule; correcting the displayed formula is the author's.

**Classification of each refuted relation (the author's msg_828: "if something is proved wrong, it was probably in
inherited obligation from standard physics that an agent smuggled into our content.").** No document is changed.
- **E-13 (AE-4-3).** Classification: (ii), a slip of sign, inside a construction that is itself inherited. The step
  that fails is the substitution of ∂L/∂g^{μν} into T_μν = −2∂L/∂g^{μν} + g_μνL (AE L86 → L94); the inherited item
  that carries it is the variational (Hilbert) stress tensor with L = ½X − V written for signature (−+++), standard
  field theory of general relativity's kind (P-AE-ACT, IMPORT; status note msg_815). Correction: the defining formula
  gives T_μν = −(∂_μϕ₁∂_νϕ₁ + ∂_μϕ₂∂_νϕ₂ + γ(∂_μϕ₁∂_νϕ₂ + ∂_μϕ₂∂_νϕ₁)) + g_μνL (`AE_4_3_computed`); keeping AE's
  displayed T instead needs L = −½X − V. AE-5-1 … AE-5-3 and AE-8-1 hold for the displayed T as certified.
- **E-14 (AE-5-4).** Classification: (i), an inherited construction. The inherited item: the metric as a field set by
  the waves' gradients, of rank 4, which is general relativity's kind of construction (the author's status note on
  AE §§3, 5, msg_815: "finite-speed field dynamics for the metric"). With it removed, the package's own premises give
  the clocks and rulers from the work integral: F = 1 − L/r (CS-6-3), dℓ = dr/f and the static line element (CS-6-5),
  and for several bodies the added squared-clock deficits (CS-8-1), each DERIVED there on its named premises M1–M5
  (agent A's `WorkIntegral`); no step of these uses M = ΣK_ab∂ϕ_a⊗∂ϕ_b, whose rank is at most 2 (`AE_5_4_computed`).
- **E-15 (AB-11-3).** Classification: (ii), a slip of a label. The column headed "Computed −dΦ/dℓ" (AB L217) lists +dΦ/dℓ = GM/r² > 0 (`AB_11_3_label_as_printed_fails`); the values themselves
  agree with GM/r² within 2·10⁻¹⁰ (`AB_11_3`). Correction: head the column "Computed dΦ/dℓ" (or print the values with
  a minus sign); the session corrects Appendix B's text.
- **New in Appendix B (Part D).** No printed relation of Appendix B is refuted. One uncovered case of the contract's
  signature was found (AB-7-1 at ħ = 0, D33); it concerns the signature, not the source, which has ħ > 0.

**In-domain conditions (E.2) in these modules.** E-21 (AB-8-1): the hypothesis `hint`, as the contract; E-22
(C2-R8-2): the hypothesis `hN'0` kept (not closed by a proof in this run); E-25 (AA-2-12): `hq : 0 < q`.

**Class D claims of these modules (prompt 2, item 7), unverified:** C2-1-1, C2-1-3, C2-R1-1, C2-R2-3, C2-R10-1,
C2-R11-2; AA-4-4; AB-0-1, AB-1-3, AB-5-3, AB-10-1, AB-11-1; AE-1-1, AE-6-1, AE-7-1; AF-0-1, AF-1-1, AF-2-5, AF-3-4,
AF-5-3, AF-6-4, AF-7-1, AF-9-1, AF-10-1, AF-14-8, AF-15-7, AF-16-1, AF-B-1, AF-C-1, AF-D-1, AF-E1-1, AF-E7-1, AF-E8-1.

## Part C · Residual goals (exact goal and missing step)

Goals stated as `def <Name>_goal : Prop` in `Gemini/B/Targets.lean` (compiles; not certified) unless a contract
signature is named. "Missing step" names mathematics within reach of mathlib (class G) or the missing library or
definition (C-ML, C-MD). No physical premise is missing for any class-G item.

| Claim | Goal | Missing step |
|---|---|---|
| C2-1-2 | `C2_1_2_goal` | second coordinate derivatives of Γ for `Coord.exterior` and the 4⁴-term Kretschmann sum (long symbolic computation) |
| C2-R3-1 | `C2_R3_1_goal` (entrywise form) | global existence/uniqueness for the linear matrix ODE on [0, s₁] (Picard/Grönwall on a compact interval); the two-fold FTC |
| C2-R4-3 | `C2_R4_3_goal` | the Grönwall estimate on the Volterra equation (needs C2-R3-1) |
| C2-A02, R2-1, R2-2, R4-1, R4-2, R4-4, R6-1, R7-3 | contract D.6 comments | E-48: covariant derivatives, geodesics, parallel transport, the exponential map, Killing symmetry |
| AA-1-1, 1-3, 2-9 | `AA_1_1_goal`, `AA_1_3_goal`, `AA_2_9_goal` | E-51: the free Schrödinger evolution of compactly supported data, its propagator form and real-analyticity |
| AA-1-2 | `AA_1_2_goal` | AA-2-4 … AA-2-7 |
| AA-2-1 | `AA_2_1_goal` | derivatives of the principal complex powers and of the Gaussian; `lapC` of a function of ‖x‖² |
| AA-2-4 | `AA_2_4_goal` | the radial (polar) lintegral formula on EuclideanSpace ℝ (Fin 3) |
| AA-2-5 | `AA_2_5_goal` | the change of variables a = a_*e^z, w = z − u in the improper integral |
| AA-2-6 | `AA_2_6_goal` | the Beta-integral kernel identity, Γ(1/2) = √π for the exponential integral, Tonelli for H ≥ 0 |
| AA-2-7 | `AA_2_7_goal` | Lebesgue differentiation applied twice |
| AA-2-8 | `AA_2_8_goal` | the coarea step on the shell (nonzero radial derivative) and the radial integral |
| AA-3-1 | `AA_3_1_goal` | balls of every prescribed volume in E3 and the lintegral of an indicator |
| AA-3-2 (ii) | `AA_3_2_ii_goal` | ∫n_s² by `gauss3` and an amplitude-matching pair of points |
| AA-3-3 | `AA_3_3_goal` | the product/chain rule for x ↦ √n e^{iθ} in a coordinate direction |
| AA-3-4, AA-3-5 | contract D.7 signatures | differentiation under the integral with `hdom`, whole-space integration by parts; the bump-function argument |
| AA-3-6 | `AA_3_6_goal` | the coordinate product rule for G(n)v_k |
| AB-9-1 (ψ-conjunct) | `OverlapCurvedTargets.AB_9_1_psi_goal` | the ψ*-variation with δ = η and δ = iη: the pointwise ε-expansion of actDens, integration by parts in the time direction (1, 0) of ℝ × E3 and in space as in AB-9-3, then `eq_zero_of_test_st` for Re and Im of R = iħψ̇ + (ħ²/2m)Δ_γψ − mΦψ (all shared steps exist; no premise missing) |
| AB-2-1, 4-1, 7-3 | comments in `OverlapCurvedTargets` | E-48 (with E-50 for AB-4-1) |
| AB-5-4 (kernel), AB-5-5 | `OverlapCurvedTargets.AB_5_5_goal` | E-49: the Green kernel of Δ_γ and the fundamental solution of the Laplacian |
| AE-3-1 | `AE_3_1_goal` | as AB-4-2 on ℝ⁴ with √−g (det g < 0) |
| AE-4-1 | `AE_4_1_goal` | Jacobi's formula for d det along a line (`Matrix.det_one_add_X_smul` and its derivative) through Real.sqrt |
| AE-6-2 | none (UD E-37) | E-54: a definition of strict hyperbolicity and the theorem relating it to det K; the term is not defined in AE |
| AF-7-2 | `AF_7_2_goal` (= `Coverage.AF_7_2_stmt`) | the energy identity (34) on ℝ³: a cutoff χ_R with whole-space integration by parts and the decay ‖x‖²|∇u| → 0, or the divergence theorem on balls (E-50) |
| AF-12-3 (A) | `AF_12_3_goal` | the Bloch bound |S_i| ≤ q/2 for n slots (Cauchy–Schwarz on the reduced 2×2 matrix of slot i), then the triangle inequality |
| AF-12-1 | `AF_12_1_goal` | the derivative of the quadratic readouts along (II.8) and the slot Pauli commutator |
| AF-2-1, 2-3 | contract D.10 signatures | differentiability of every coefficient of (1); symmetry of second derivatives |
| AF-2-4, 5-2, E4-1 | contract D.10 signatures | uniqueness (and for AF-5-2 global existence) for linear ODEs with continuous coefficients (`ODE_solution_unique_of_mem_Icc` on compact intervals) |
| AF-3-1, 3-2, A-1, A-2 | contract D.10 signatures | product/chain rules for matrix frames with entrywise derivatives; the derivative of U†U = 1 |
| AF-6-2, 6-3 | contract D.10 signatures | the product rule for K(τ)b(τ); Hamilton's identity by the chain rule; an explicit nonlinear conserving flow |
| AF-11-2 | contract D.10 signature, to restate | `NormedSpace.exp` has no field argument at the pinned mathlib; a local normed-algebra instance on matrices |
| AF-12-4 | contract D.10 signature | global existence/uniqueness for the coupled C1 system (Picard–Lindelöf with the bounds (II.13); needs AF-12-3) |
| AF-14-4, 14-5, 7-6 | contract D.10 signatures | conditional on AF-14-3 (C-ML); the contraction on `BoundedContinuousFunction E3 ℝ` needs the continuity of K_e v |
| AF-14-2, 14-3, 14-6 | `AF_14_2_goal`, `AF_14_3_goal`, `AF_14_6_goal` | E-49: the Newtonian potential, the shell theorem, regularity |
| AF-8-2, 12-5, 14-9, E9-1 | none (C-MD) | E-44: C-PHASE's conditional phase measure; FG1's H_on and δH_on/δe = N; the conjunction on D_fin |

Signature changes forced by the pinned Lean and mathlib (written down, not reopening the contract): `NormedSpace.exp`
takes no field argument (AF-11-2); `ContDiff.differentiable` takes `n ≠ 0`; `integral_finset_sum` is
`integral_finsetSum`; `Real.le_sqrt` takes two hypotheses; matrix-valued signatures of D.6 need a normed instance
on `Matrix`, so the goals of C2-R3-1 and C2-R4-3 are stated entrywise; `ContDiff ℝ ⊤` is the analytic class ω,
so every test-function hypothesis is written `ContDiff ℝ (⊤ : ℕ∞)` (C^∞; D31).

## Part D · Appendix B's block (msg_825: each appendix finished and published on its own; Appendix B first)

**Modules of the block** (each builds with the preceding ones; nothing else of the project is needed):
1. `Gemini.A.Defs` (agent A; definitions only: `E3`, `lap3`, `WaveCore.dx`);
2. `Gemini.B.Data` (generated by `reports/scripts/B_gen_data.py` from Appendix B L196–219; its Appendix E and F
   entries are not used by the block);
3. `Gemini.B.OverlapCurved` (certified);
4. `Gemini.B.OverlapCurvedTargets` (goals, not certified; imports only `Gemini.B.OverlapCurved`).
Mathlib at the pinned commit. `Gemini.B.Targets` no longer holds Appendix B's goals.

**Build result.** `lake build Gemini.B.OverlapCurved Gemini.B.OverlapCurvedTargets`: "Build completed successfully".
`lake env lean Gemini/B/OverlapCurved.lean` (log `reports/logs/B_OverlapCurved.log`): 0 errors, 54 theorems, each
depending only on `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `admit`, `axiom`, `native_decide` or
`@[implemented_by]`. `Gemini/B/OverlapCurvedTargets.lean` (log `reports/logs/B_OverlapCurvedTargets.log`): 0 errors.

**AB's final counts (31 claims).**
- Verified (certified): **20** — AB-1-1, 1-2, 4-2, 5-1, 5-2, 6-1, 6-2, 6-3, 6-4, 7-1, 7-2, 7-4, 8-1, 8-2, 8-3, 9-2,
  9-3, 9-4, 11-2, 11-3 (with the label refutation of E-15). New in this block: AB-4-2, 5-1, 5-2, 6-2, 7-1, 7-2, 9-3.
- Verified conditionally: **0** (AB-7-1 carries the added hypothesis ħ ≠ 0, D33, which is not a claim).
- Blocked with goal: **6** — C-ML **5** (AB-2-1, E-48; AB-4-1, E-48 and E-50; AB-5-4's Green kernel, E-49, its
  double-integral step verified; AB-5-5, E-49; AB-7-3, E-48), C-MD **0**, other **1** (AB-9-1: its Φ-conjunct is
  verified, `AB_9_1_phi`; its ψ-conjunct, the Schrödinger–Poisson equation from the ψ*-variation, is not completed in
  this run, goal `AB_9_1_psi_goal` with the exact remaining step; no physical premise is missing).
- Non-formal (class D): **5** — AB-0-1, 1-3, 5-3, 10-1, 11-1.

**Shared steps, written once (msg_810)** and used by AB-4-2, 5-1, 5-2, 6-2, 7-1, 7-2, 9-1, 9-3: the C¹ regularity of
det γ, γ⁻¹ and √γ (`det_contDiff`, `inv_entry_contDiffAt`, `sqrtg_contDiffAt`, `wgrad_contDiffAt`); the identities
`gradG_sqrtg`, `gradG_symm`, `div_wgrad`; integrability of compactly supported products (`cs_mul_integrable`,
`pdx_test`); the fundamental lemma on an open set of ℝ³ and on ℝ × ℝ³ (`eq_zero_of_test`, `eq_zero_of_test_st`);
space slices (`slice_fderiv`, `slice_contDiff`, `wgrad_st_contDiff`); and the product and chain rules for Δ_γ
(`lapG_mul`, `lapG_comp`, `gradG_comp_right`).

**Rules in this block.** AB-9-3 and AB-9-4 are kept as stated after the edit run: Φ obeys a same-time elliptic
constraint, and finite propagation is general relativity's premise (P-L3-RET), a comparison benchmark, not this
model's (rule 8; burden on that premise; the deciding observation is P-L3-RET's, contract B.7). Imports the block's
results rest on: P-AB-SP (Schrödinger–Poisson, IMPORT; AB-7-1, 7-2), P-AB-CAL (λ = 4πG, IMPORT; AB-7-4), P-L1-PROB
(IMPORT; AB-1-2, 9-4); unreviewed: P-AB-HPHI ("an additional physical postulate", UNTRACED, law list; AB-4-2, 5-1,
5-2), P-AB-ACT (UNTRACED; AB-9-1, 9-3), P-AB-GEOM, P-AB-SRC (UNTRACED). No rule of physics was added; no claim was
weakened. Differences recorded for the new theorems: D31 (C^∞ test functions; AB-4-2, 9-3, 9-1), D32 (AB-9-1's
Φ-conjunct only), D33 (ħ ≠ 0 added to AB-7-1, an uncovered case of the signature), D34–D36 (as the contract).
No document was changed; the session corrects Appendix B L217 (E-15).
