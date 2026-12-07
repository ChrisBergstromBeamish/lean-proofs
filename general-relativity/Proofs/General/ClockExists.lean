import Mathlib
import Proofs.FieldEquations.CurvatureForm

/-!
# General/ClockExists: a clock rate of Document 6's class needs a density read that is continuous

Module `Proofs.General.ClockExists`, new in round 7 (LEAN-WRITER-7G, 7 December 2026;
`plan\ROUND7_WRITING_PLAN.md`, ROOT-G round 7, # 1). Imports Mathlib and
`Proofs.FieldEquations.CurvatureForm` (`lapBeltrami`, `pd3`, `E3`), the file card R266 (b) step 1
includes.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section
prints the axioms of every theorem. No existing file of the root is changed by it.

* **`clock_class_needs_continuous_density`** (register row R266, part (b); FROZEN.json row index
  434; WRITE from card `proof_cards\R266_CLOCK-EXIST.md`, part (b); derivation
  `docs\gr-field-equations\derive\DERIVE-CLOCK-EXIST.md`, CHECKED AND FIXED).
* Six lemmas of mathematics, for steps 2 and 3 of its card's pseudo code: `pd3_eq_fderiv`,
  `contDiffOn_pd3`, `continuousOn_pd3` (the partial derivative `pd3` of `CurvatureForm.lean` on an
  open set), `contDiffOn_det`, `contDiffOn_adjugate`, `contDiffOn_inv_entry` (the determinant, the
  adjugate and the inverse of a matrix whose entries have one continuous derivative).

Part (a) of the same card, `clock_rate_exists` (existence of the clock rate), is NOT here: it is not
frozen (CHECK-FREEZE-7, DO NOT FREEZE: it waits on mathematics Mathlib does not hold, the energy
space D^{1,2} with weak gradients, truncation, De Giorgi–Nash–Moser and Harnack; the card names the
gap piece by piece). This module holds part (b) alone, as the writing plan says.

Physics item 8 (DERIVE-CLOCK-EXIST section 0 item 7 and section 6, point (c), as fixed after
CHECK-HOLD-G section 1.6; general relativity's side is IMPORT, comparison side, never a premise
here). The premises of general relativity the row touches: E1, "The amount of energy of the source
is one number, fixed at infinite distance, the same for every observer" (Document 6's E1; read place
by place, the amount per grid volume given in A's units independently of the clock rates at its
places: reading A, UNTRACED as a reading of E1); and E3, "The change of clocks, rulers and readings
between observers at different places is fixed only by a metric obtained from field equations, so
the integral of f · dr between the places cannot give it" (Document 6's E3). What the derivation
shows: within law (P), for every rulers of the class, the clock rate reaches zero at some place
exactly when the amount is placed in A's units outside the image of A3.2's conversion (sup u ≥ 1;
CE-3, CE-4); every such amount is the conversion of no density read at its places; with A3.2's
conversion at every place (reading B, the files' law (P)) the clock rate is positive at every
place for every distribution of nonnegative bounded density read of finite total (CE-1). On the
comparison side this is the step of his one fixed number (E1): his printed first approximation,
(70) g₄₄ = 1 − α/r with α fixed by M (70a), reaches g₄₄ = 0 at r = α once taken past the condition
he prints ("in erster Näherung"). It is not the step of a solution: his still time–time equation
has law (P)'s form with the reading at each place multiplied by the clock rate, so by CE-1's
argument every still solution whose rulers are of the class on all of ℝ³ and whose ε + Σpᵢ is
nonnegative, bounded and of finite total has 0 < f < 1 at every place; the textbook surface of zero
clock rate is reached only with rulers outside the class or a source that is not bounded (E3, with
E1 for its one constant α). The burden is on E1 and E3. The observation that could decide: the
largest redshift factor at which any quantum from a place is registered (Document 6 3.6), finite
for every place under reading B; for a solution, what would have to be computed: the rulers
Document 6 3.3 gives an arrangement from the integral of f · dr, against the rulers of the
comparison side's solution at the places where its clock rate tends to zero. This module carries
CE-2 (iii) only: where the clock rate is positive with two continuous derivatives and the rulers are
of the class, law (P) makes the density read continuous. Point (c) rests on CE-1 (part (a),
`clock_rate_exists`, not frozen) and on CE-3 and CE-4 (ONE-LINE once the kernel representation
stands), none of them in Lean yet. Nothing here places a causal boundary: each observer's stays at a
finite value of the integral of f · dr (`own_length_surface_of_every_observer`).

The statement is the text frozen in `plan\FROZEN.json` row index 434, byte for byte, from
`gemini_scratch\freeze_prep_7\FP7_R266.lean` line 63, where it stands under
`open Proofs.FieldEquations in`, as here.
-/

open Filter Topology
open scoped ContDiff

namespace Proofs.General.ClockExists

open Proofs.FieldEquations

/-- A step of card R266 (b), step 2 (the partial derivatives of `f`): on an open set `U` where `F`
has one continuous derivative, the partial derivative `pd3 F y i` of `CurvatureForm.lean` (the
derivative of `F` along the coordinate line `i` through `y`) is the derivative of `F` at `y` applied
to the `i`-th coordinate vector. Mathematics (the derivative of a composition, Mathlib
`HasFDerivAt.comp_hasDerivAt` with `hasDerivAt_update`). -/
lemma pd3_eq_fderiv {U : Set E3} (hU : IsOpen U) {F : E3 → ℝ} (hF : ContDiffOn ℝ 1 F U)
    {y : E3} (hy : y ∈ U) (i : Fin 3) : pd3 F y i = fderiv ℝ F y (Pi.single i 1) := by
  have hd : DifferentiableAt ℝ F y :=
    (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have h1 : HasDerivAt (Function.update y i) (Pi.single i (1 : ℝ)) (y i) :=
    hasDerivAt_update y i (y i)
  have h3 : HasFDerivAt F (fderiv ℝ F y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]; exact hd.hasFDerivAt
  exact (h3.comp_hasDerivAt (y i) h1).deriv

/-- A step of card R266 (b), step 2 ("and of ∇f"): if `F` has two continuous derivatives on an open
set `U`, each partial derivative `y ↦ pd3 F y i` has one continuous derivative on `U`. Mathematics
(Mathlib `ContDiffOn.fderiv_of_isOpen`). -/
lemma contDiffOn_pd3 {U : Set E3} (hU : IsOpen U) {F : E3 → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (i : Fin 3) : ContDiffOn ℝ 1 (fun y => pd3 F y i) U := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ F y (Pi.single i 1)) U :=
    (hF.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  refine h1.congr fun y hy => ?_
  exact pd3_eq_fderiv hU (hF.of_le (by norm_num)) hy i

/-- A step of card R266 (b), step 3 ("a sum of partial derivatives of a C¹ function"): if `F` has
one continuous derivative on an open set `U`, each partial derivative `y ↦ pd3 F y i` is continuous
on `U`. Mathematics (Mathlib `ContDiffOn.continuousOn_fderiv_of_isOpen`). -/
lemma continuousOn_pd3 {U : Set E3} (hU : IsOpen U) {F : E3 → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (i : Fin 3) : ContinuousOn (fun y => pd3 F y i) U := by
  have h1 : ContinuousOn (fun y => fderiv ℝ F y (Pi.single i 1)) U :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine h1.congr fun y hy => ?_
  exact pd3_eq_fderiv hU hF hy i

/-- A step of card R266 (b), step 2 ("ContDiff of `Matrix.det`"): for every finite index type, if
every entry of `M` has one continuous derivative on `U`, so has `x ↦ det (M x)` (Leibniz's sum,
Mathlib `Matrix.det_apply'`). Mathematics. -/
lemma contDiffOn_det {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set E3}
    {M : E3 → Matrix ι ι ℝ} (hM : ∀ i j, ContDiffOn ℝ 1 (fun x => M x i j) U) :
    ContDiffOn ℝ 1 (fun x => (M x).det) U := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

/-- A step of card R266 (b), step 2 (towards "the matrix inverse on invertible matrices"): every
entry of the adjugate of `M` has one continuous derivative on `U` when every entry of `M` has
(Mathlib `Matrix.adjugate_apply`: each entry is a determinant). Mathematics. -/
lemma contDiffOn_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set E3}
    {M : E3 → Matrix ι ι ℝ} (hM : ∀ i j, ContDiffOn ℝ 1 (fun x => M x i j) U) (i j : ι) :
    ContDiffOn ℝ 1 (fun x => (M x).adjugate i j) U := by
  simp_rw [Matrix.adjugate_apply]
  apply contDiffOn_det
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, ite_true]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_apply, hab, ite_false]
    exact hM a b

/-- A step of card R266 (b), step 2 ("the matrix inverse on invertible matrices"): where `det M ≠ 0`
on `U` and every entry of `M` has one continuous derivative on `U`, so has every entry of `M⁻¹`
(Mathlib `Matrix.inv_def`: `M⁻¹ = (det M)⁻¹ • adjugate M`). Mathematics. -/
lemma contDiffOn_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set E3}
    {M : E3 → Matrix ι ι ℝ} (hM : ∀ i j, ContDiffOn ℝ 1 (fun x => M x i j) U)
    (hdet : ∀ x ∈ U, (M x).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ 1 (fun x => (M x)⁻¹ i j) U := by
  have h : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * (M x).adjugate i j := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp_rw [h]
  exact ((contDiffOn_det hM).inv hdet).mul (contDiffOn_adjugate hM i j)

open Proofs.FieldEquations in
/-- **A clock rate of Document 6's class needs a density read that is continuous** (register row
R266, part (b); card `proof_cards\R266_CLOCK-EXIST.md`, part (b); FROZEN.json row index 434).

For every open set `U` of the grid `E3` (three distance coordinates, `lapBeltrami` on `E3`),
every `f` with two continuous derivatives on `U` and `f > 0` there, every rulers `h` whose entries
have one continuous derivative on `U` and which are positive definite at every place of `U`, every
`ρ`, every `C ≠ 0` and every `G > 0`: if law (P), `C²·Δ_h f = 4πG·ρ·f`, holds at every place of
`U`, then `ρ` is continuous on `U`. So every distribution whose density read jumps somewhere in `U`
has no clock rate of the class on `U`: the general counterexample to the row's class clause
"f > 0 with two continuous derivatives" (DERIVE-CLOCK-EXIST, CE-2 (iii)).

Inputs (card R266 (b), labelled): `U` open in `E3` (MATH); `f` with two continuous derivatives on
`U` and `f > 0` there (MATH: Document 6's class); `h` with one continuous derivative, entry by
entry, and positive definite on `U` (DEFINITION: the rulers of the class); `ρ` with
`C²·lapBeltrami h f x = 4πG·ρ x·f x` at every `x ∈ U` (law (P) at every place, DERIVED in Document 6
on H-P, carried here as the statement's equation); `C ≠ 0`, `G > 0` (card R266 (b)'s inputs read
"C ≠ 0, G ≠ 0": the frozen `0 < G` is narrower than the card, and the proof needs only `G ≠ 0`, for
`4πG·f ≠ 0`). The proof does not use `C ≠ 0`: the conclusion holds without it (the frozen text
carries it; nothing is dropped from the statement). REV-LEAN-7G note N7G-1 states the theorem
without `hC` and with `G ≠ 0`, compiled, for the next freeze. Premises of the row: law (P) in
divergence form (DERIVED in Document 6 3.2 (iii) on
H-P, HINT, and the law of gravity at infinite distance, OBSERVED) carried as the statement's
equation; A3.1, A3.2 (through the density read). Anchor: A3.1, A3.2; L5 (OBSERVED, AN-5);
f → 1 (DEFINITION, A's units). Class: GENERAL in its allowed case (three distance coordinates;
CHECK-FREEZE-7: "GENERAL in the allowed case (three distance coordinates)"): every open `U`, every
`f` of the class,
every rulers `h`, every `ρ`, every `C ≠ 0`, every `G > 0`. A member of the class: `U = univ`,
`f = 1`, `h = 1`, `ρ = 0`, `C = G = 1` (every hypothesis met; `lapBeltrami 1 1 = 0`). Physics
item 8, in full in the module header: DERIVE-CLOCK-EXIST point (c), the premises E1 and E3 of
general relativity, the burden on them. This theorem is mathematics on law (P), a hypothesis here:
it carries CE-2 (iii), not point (c)'s zero clock rate (CE-1, CE-3, CE-4: none in Lean yet), and it
places no causal boundary.

Pseudo code (card `proof_cards\R266_CLOCK-EXIST.md`, part (b), word for word):
  1. include `Proofs/FieldEquations/CurvatureForm.lean` (`lapBeltrami`, `pd3`).
  2. step: y ↦ √(det h y)·(h y)⁻¹·∇f(y) has one continuous derivative on U (ContDiff of `Matrix.det`, of the matrix inverse on invertible matrices, of `Real.sqrt` on (0, ∞), and of ∇f).
  3. step: so `lapBeltrami h f` is continuous on U (a sum of partial derivatives of a C¹ function, times a continuous factor).
  4. step: ρ = C²·lapBeltrami h f/(4πG·f) on U, a quotient of continuous functions with f ≠ 0.

This proof follows the four steps: step 2 is `hg` (with `contDiffOn_det`, `contDiffOn_inv_entry`,
Mathlib `ContDiffOn.sqrt` on `det h > 0`, which `Matrix.PosDef.det_pos` gives, and
`contDiffOn_pd3`); step 3 is `hL` (with `continuousOn_pd3` and `continuousOn_finsetSum`); step 4 is
the last lines (`ContinuousOn.div` and `ContinuousOn.congr`).

Gate (CHECK-FREEZE-7, row 48 of its section 5: FREEZE AS PROPOSED; CHECK-HOLD-G section 7: GO,
POSSIBLE): 1 PASS; 2 PASS (three coordinates the allowed case); 3 PASS (Document 6 NU-7;
force-gravity-overlap C5; gr-compared-our-definition 3.3 (vi), A.3); 4 PASS (uniqueness only on
file); 5 PASS; 6 PASS; 7 POSSIBLE, now proved; 8 PASS. G8: N = 1 (general in the allowed case),
S = W = T = 0.

Placement (LEAN-WRITER-7G, 7 December 2026): register row R266, `plan\ROUND7_WRITING_PLAN.md`
ROOT-G round 7 # 1 (WRITE); the statement is the text frozen in `plan\FROZEN.json` row index 434,
byte for byte (`tools\freeze_hash.py` `sha256_full` a47664418090845e...). -/
theorem clock_class_needs_continuous_density (U : Set E3) (hU : IsOpen U)
    (f : E3 → ℝ) (hf : ContDiffOn ℝ 2 f U) (hfpos : ∀ x ∈ U, 0 < f x)
    (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (hh : ∀ i j, ContDiffOn ℝ 1 (fun x => h x i j) U)
    (hpd : ∀ x ∈ U, (h x).PosDef)
    (ρ : E3 → ℝ) (C G : ℝ) (hC : C ≠ 0) (hG : 0 < G)
    (hP : ∀ x ∈ U, C ^ 2 * lapBeltrami h f x = 4 * Real.pi * G * ρ x * f x) :
    ContinuousOn ρ U := by
  -- the conclusion holds without `hC` (see the docstring); the frozen text carries it
  have _ := hC
  -- step 2
  have hdet : ∀ x ∈ U, 0 < (h x).det := fun x hx => (hpd x hx).det_pos
  have hS : ContDiffOn ℝ 1 (fun x => Real.sqrt (h x).det) U :=
    (contDiffOn_det hh).sqrt fun x hx => (hdet x hx).ne'
  have hI : ∀ i j, ContDiffOn ℝ 1 (fun x => (h x)⁻¹ i j) U :=
    contDiffOn_inv_entry hh fun x hx => (hdet x hx).ne'
  have hp : ∀ j, ContDiffOn ℝ 1 (fun y => pd3 f y j) U := fun j => contDiffOn_pd3 hU hf j
  have hg : ∀ i, ContDiffOn ℝ 1
      (fun y => Real.sqrt (h y).det * Matrix.mulVec (h y)⁻¹ (fun j => pd3 f y j) i) U := by
    intro i
    refine hS.mul ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ => (hI i j).mul (hp j)
  -- step 3
  have hL1 : ContinuousOn (fun x => (Real.sqrt (h x).det)⁻¹) U :=
    hS.continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 (hdet x hx)).ne'
  have hL2 : ContinuousOn (fun x => ∑ i ∈ Finset.univ,
      pd3 (fun y => Real.sqrt (h y).det * Matrix.mulVec (h y)⁻¹ (fun j => pd3 f y j) i) x i) U :=
    continuousOn_finsetSum Finset.univ fun i _ => continuousOn_pd3 hU (hg i) i
  have hL : ContinuousOn (lapBeltrami h f) U := hL1.mul hL2
  -- step 4
  have hq : ContinuousOn (fun x => C ^ 2 * lapBeltrami h f x / (4 * Real.pi * G * f x)) U :=
    (continuousOn_const.mul hL).div (continuousOn_const.mul hf.continuousOn)
      fun x hx => by have := hfpos x hx; positivity
  refine hq.congr fun x hx => ?_
  have hne : 4 * Real.pi * G * f x ≠ 0 := by have := hfpos x hx; positivity
  rw [eq_div_iff hne]
  linear_combination -(hP x hx)

/-! ## Axioms -/

#print axioms pd3_eq_fderiv
#print axioms contDiffOn_pd3
#print axioms continuousOn_pd3
#print axioms contDiffOn_det
#print axioms contDiffOn_adjugate
#print axioms contDiffOn_inv_entry
#print axioms clock_class_needs_continuous_density

end Proofs.General.ClockExists
