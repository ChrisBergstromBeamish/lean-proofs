import Mathlib
import Gemini.B.BornExponent
import Proofs.FieldEquations.CurvatureForm

/-!
# ODDS · CurvedOdds: the collapse's odds are greater in curved space than in flat space, and they
make the force (the offset of their centre, msg_925)

Module `Proofs.Odds.CurvedOdds` (task ODDS, 1 December 2026; written by a Claude agent, no Codex).
Imports Mathlib, `Gemini.B.BornExponent` (Appendix A: `AA_2_11`) and
`Proofs.FieldEquations.CurvatureForm` (FIELD-1: the held rulers `heldMetric`, `heldMetric_det`;
through `OneBody`, the clock `fdrClock` of one body).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

## The author's words (HINTS, archived word for word)

* msg_994: "The odds are in the forces document on github. It's where we show that the probability
  is greater in curved space then flat space. ... The lean proof is fundamental to everything in
  the forces section."
* msg_991: "We already calculated the odds, but we can made this more explicit. It's a result of
  the forces, and how curvature causes this. We need to link to the lean proof."
* msg_962: "if collapse happens on space that has uneven cuvature, there is a higher probability
  it favours the higher curvature. Overlaps cause higher curvature. So, we NEED an overlap. (This
  logic could be a lean proof...)"
* msg_993: "the prose for all premises and axioms CANNOT be load bearing ... All prose must be
  accompanied by math, and the math is load bearing."

So every docstring below is narrative only; the statement of each theorem is the math.

## The setup

A wave gives each option (a cell of the flat reference map, the grid of the frame of the
calculation) its share `p i`. The local rulers give each option its physical volume per unit of
flat volume, `w i` (the local factor; for the held rulers `w = √det h = 1/f`). The odds of option
`i` are `odds p w i = p i w i / Σ_j p j w j`; their centre on the grid is `centre p w x`.

## The premises, at their labels (each a named hypothesis where it is used)

* **P-AA-SAMPLE** (the paper's Section 11, assumption 2; `BornExponent` header; UNTRACED): the
  chance of a region is its share of the physical volume. Here: `UniformPhysVolSampling`.
* **P-AA-ISO, read on the local rulers** (UNTRACED): the wave's stretch is the same in every
  direction relative to the local rulers, `γ = λ² h`. Here: the form of `hgeom` in
  `odds_from_held_geometry`; `iso_on_local_rulers` is its mathematics.
* **The wave's own factor** (AA-2-10, AA-2-11: `q = V|ψ|²`, DERIVED in Appendix A on P-L1-VOL and
  P-AA-LOC, both UNTRACED), read on the local rulers as the paper's eq. (8) reads it on a reference
  `h`, and as its Section 10 reads the square rule on the local ruler volume `dV_h`. Here: `hwave`.
* **P-WAVE-KEPT** (UNTRACED): the share `p i` per grid cell is the wave's own, as before the other
  body was near; the other body changes the local rulers. Here: `p` is the same function in the
  flat and the curved odds.
* **CS-P15, the held rulers** (`heldMetric`: the ruler along the force at `f`, the rulers across it
  unchanged): DERIVED for one body (OB-4, with special relativity at one place, IMPORT); carried
  over for several bodies, UNTRACED.
* **The one-body clock** `fdrClock S r = √(1 − L/r)` outside `L` (OB-6 `oneBody_clock`, on its
  inputs at their labels).
* ODDS-5 only: **P-TICK2** (UNTRACED): the offset per collapse tick is an acceleration times the
  tick squared, `acc = offset/τ²`. **P-SPREAD-TICK** (UNTRACED; msg_860, HINT: "My intuition is
  that the wave is vibrating at a speed of C, but this is just a guess."): the wave's spread is
  `C τ`. **P-LOCAL-READ** (UNTRACED): the offset and the spread are read on the held ruler at the
  wave's centre. **Premise 3's clock step** on the held ruler (the paper's premise 3; OB-5 form).

## Contents

1. ODDS-1, the odds are the share of physical volume: `odds_eq_share_of_physical_volume`,
   `iso_on_local_rulers`, `held_volume_factor`, `iso_on_held_rulers`, `odds_from_held_geometry`,
   `odds_region`, `odds_region_flat` (with `w = 1` it is `AA_2_11`).
2. ODDS-2, curved space raises the odds over flat space: `odds_gt_flat_iff`,
   `curved_odds_sub_flat` (the exact difference), `curved_odds_gt_flat`, `curved_odds_strictMono`,
   `curved_region_odds_gt_flat`.
3. ODDS-3, the odds move the centre toward the larger local factor: `centre`,
   `centre_eq_odds_mean`, `offset_eq`, `MirrorSymmetric`, `twice_sum`, `pair_term_nonneg`,
   `no_curvature_no_offset`, `favours_higher_factor`, `favours_higher_factor_strict`,
   `two_point_offset`. These restate `centre`, `offset_eq`, `Symmetric`, `twice_sum`,
   `no_overlap_no_force`, `favours_higher_weight` and `two_point_offset` of
   the module `Forces.Shared.CollapseOffset` (file `CollapseOffset.lean`, another Lean project),
   proved again here; the strict form is new.
4. ODDS-4, gravity's local factor from the held rulers: `held_odds_eq_clock_odds`,
   `slower_clock_greater_odds`, `slower_clock_odds_rise`, `held_rulers_favour_slower_clock`,
   `fdrClock_le`, `fdrClock_lt`, `offset_toward_body`, `offset_toward_body_strict`.
5. ODDS-5, from the offset toward an acceleration, as far as it goes: `two_point_offset_clock`
   (exact), `slope_along`, `value_along`, `offset_first_order` (offset/s² → spread² · (ln w)′),
   `offset_first_order_clock` (with `w = 1/f`: → −spread² · (ln f)′), `acc_of_candidates`,
   `acceleration_candidate_grid`, `held_reading_identity`, `acceleration_candidate_held`,
   `hold_of_clock_step`, `acceleration_candidate_held_eq_hold`. It stops at P-TICK2,
   P-SPREAD-TICK and P-LOCAL-READ, which no derivation on file gives.
6. The headline, `odds_greater_in_curved_space`, bundles ODDS-1 to ODDS-4.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Finset Filter Topology MeasureTheory

namespace Proofs.Odds

open Proofs.KnownFalse.HiddenStaticConstant

variable {ι : Type*} [Fintype ι]

/-! ## 1. ODDS-1: the odds are the share of physical volume -/

/-- The odds of option `i`: its share of the products `p j * w j`, with `p j` the wave's share of
option `j` on the flat reference map and `w j` the physical volume per unit of flat volume there
(the local factor). -/
noncomputable def odds (p w : ι → ℝ) (i : ι) : ℝ := p i * w i / ∑ j, p j * w j

/-- **P-AA-SAMPLE** (UNTRACED), on finitely many options: the chance `P i` of option `i` is its
share of the physical volume, `P i = vol i / Σ_j vol j`. -/
def UniformPhysVolSampling (P vol : ι → ℝ) : Prop := ∀ i, P i = vol i / ∑ j, vol j

/-- The physical volume of option `i` is the wave's own factor `V p i` times the local factor
`w i`: `vol i = V p i w i`. (`odds_from_held_geometry` obtains this form from the wave's stretch
measured on the held rulers.) -/
def PhysVolOfOption (V : ℝ) (p w vol : ι → ℝ) : Prop := ∀ i, vol i = V * p i * w i

/-- **ODDS-1.** On P-AA-SAMPLE, with the physical volume of each option the wave's own factor
times the local factor, the chance of option `i` is `p i w i / Σ_j p j w j`. -/
theorem odds_eq_share_of_physical_volume (P vol p w : ι → ℝ) (V : ℝ) (hV : 0 < V)
    (hsample : UniformPhysVolSampling P vol) (hvol : PhysVolOfOption V p w vol) :
    ∀ i, P i = odds p w i := by
  intro i
  have hsum : ∑ j, vol j = V * ∑ j, p j * w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hvol j]; ring
  unfold odds
  rw [hsample i, hvol i, hsum, show V * p i * w i = V * (p i * w i) by ring,
    mul_div_mul_left _ _ hV.ne']

/-- The wave's stretch on the local rulers (P-AA-ISO read on `h`): for `γ = λ² h` in three
dimensions, `√det γ = λ³ √det h`. Mathematics. -/
theorem iso_on_local_rulers (lam : ℝ) (hl : 0 < lam) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    Real.sqrt ((lam ^ 2 • h).det) = lam ^ 3 * Real.sqrt h.det := by
  rw [Matrix.det_smul, Fintype.card_fin, show (lam ^ 2) ^ 3 = (lam ^ 3) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_pos hl 3).le]

/-- **The local factor of the held rulers** (CS-P15, with FIELD-1's `heldMetric_det`,
`det h = 1/F`): the physical volume per unit of grid volume is `√det h = 1/√F = 1/f`. -/
theorem held_volume_factor (Fv : ℝ) (n : Proofs.FieldEquations.E3) (hF : 0 < Fv)
    (hn : ∑ j, n j ^ 2 = 1) :
    Real.sqrt (Proofs.FieldEquations.heldMetric Fv n).det = 1 / Real.sqrt Fv := by
  rw [Proofs.FieldEquations.heldMetric_det Fv n hn, Real.sqrt_div' 1 hF.le, Real.sqrt_one]

/-- The wave's stretch on the held rulers: `√det(λ² h) = λ³ · (1/f)`. -/
theorem iso_on_held_rulers (lam Fv : ℝ) (n : Proofs.FieldEquations.E3) (hl : 0 < lam)
    (hF : 0 < Fv) (hn : ∑ j, n j ^ 2 = 1) :
    Real.sqrt ((lam ^ 2 • Proofs.FieldEquations.heldMetric Fv n).det) =
      lam ^ 3 * (1 / Real.sqrt Fv) := by
  rw [iso_on_local_rulers lam hl, held_volume_factor Fv n hF hn]

/-- **ODDS-1 from the geometry of the held rulers.** Premises: P-AA-SAMPLE (`hsample`); P-AA-ISO
read on the held rulers, the physical volume of cell `i` being `√det(λᵢ² hᵢ)` times its grid volume
`v0 i` (`hgeom`); the wave's own factor, `λᵢ³ v0 i = V p i` (`hwave`: AA-2-10's `q = V|ψ|²` read on
the local rulers, with P-WAVE-KEPT). Then the chance of option `i` is its odds with the local
factor `1/f = 1/√F`. -/
theorem odds_from_held_geometry (P vol p v0 lam Fv : ι → ℝ) (n : ι → Proofs.FieldEquations.E3)
    (V : ℝ) (hV : 0 < V) (hlam : ∀ i, 0 < lam i) (hF : ∀ i, 0 < Fv i)
    (hn : ∀ i, ∑ k, n i k ^ 2 = 1)
    (hsample : UniformPhysVolSampling P vol)
    (hgeom : ∀ i, vol i =
      Real.sqrt ((lam i ^ 2 • Proofs.FieldEquations.heldMetric (Fv i) (n i)).det) * v0 i)
    (hwave : ∀ i, lam i ^ 3 * v0 i = V * p i) :
    ∀ i, P i = odds p (fun j => 1 / Real.sqrt (Fv j)) i := by
  refine odds_eq_share_of_physical_volume P vol p (fun j => 1 / Real.sqrt (Fv j)) V hV hsample
    (fun i => ?_)
  show vol i = V * p i * (1 / Real.sqrt (Fv i))
  rw [hgeom i, iso_on_held_rulers (lam i) (Fv i) (n i) (hlam i) (hF i) (hn i)]
  calc lam i ^ 3 * (1 / Real.sqrt (Fv i)) * v0 i
      = (lam i ^ 3 * v0 i) * (1 / Real.sqrt (Fv i)) := by ring
    _ = V * p i * (1 / Real.sqrt (Fv i)) := by rw [hwave i]

/-- **ODDS-1 for regions.** With physical volume density `V|ψ|² w` on the grid (the wave's own
factor times the local factor), the share of physical volume in `B` is
`∫_B |ψ|² w / ∫ |ψ|² w`: `V` cancels. -/
theorem odds_region (V : ℝ) (hV : 0 < V) (ψ : GUT.E3 → ℂ) (w : GUT.E3 → ℝ) (B : Set GUT.E3) :
    (∫ x in B, V * Complex.normSq (ψ x) * w x) / (∫ x, V * Complex.normSq (ψ x) * w x) =
      (∫ x in B, Complex.normSq (ψ x) * w x) / ∫ x, Complex.normSq (ψ x) * w x := by
  simp_rw [mul_assoc V]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hV.ne']

/-- **ODDS-1 tied to `AA_2_11`.** In flat space (`w = 1`), for a normalized wave, the share of
physical volume in `B` is Appendix A's `(∫_B V|ψ|²)/V`, which `AA_2_11` (P-AA-SAMPLE with
`q = V|ψ|²`) shows is `∫_B |ψ|²`. -/
theorem odds_region_flat (V : ℝ) (hV : 0 < V) (ψ : GUT.E3 → ℂ) (B : Set GUT.E3)
    (hnorm : ∫ x, Complex.normSq (ψ x) = 1) :
    (∫ x in B, V * Complex.normSq (ψ x) * 1) / (∫ x, V * Complex.normSq (ψ x) * 1) =
        (∫ x in B, V * Complex.normSq (ψ x)) / V ∧
      (∫ x in B, V * Complex.normSq (ψ x)) / V = ∫ x in B, Complex.normSq (ψ x) := by
  refine ⟨?_, GUT.BornExponent.AA_2_11 V hV ψ B⟩
  have hV1 : ∫ x, V * Complex.normSq (ψ x) = V := by rw [integral_const_mul, hnorm, mul_one]
  simp only [mul_one]
  rw [hV1]

/-! ## 2. ODDS-2: curved space raises the odds over flat space -/

/-- **ODDS-2, the general form.** The odds of option `i` exceed its flat odds `p i / Σ p` exactly
when its local factor exceeds the wave's mean local factor `Σ p w / Σ p`. -/
theorem odds_gt_flat_iff (p w : ι → ℝ) (i : ι) (hp : 0 < p i) (hP : 0 < ∑ j, p j)
    (hPW : 0 < ∑ j, p j * w j) :
    p i / ∑ j, p j < odds p w i ↔ (∑ j, p j * w j) / ∑ j, p j < w i := by
  unfold odds
  rw [div_lt_div_iff₀ hP hPW, div_lt_iff₀ hP]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The total with the local factor 1 at every option but `i`. -/
theorem sum_mul_split [DecidableEq ι] (p w : ι → ℝ) (i : ι) (hw : ∀ j, j ≠ i → w j = 1) :
    ∑ j, p j * w j = p i * w i + ∑ j ∈ univ.erase i, p j := by
  have h1 : ∑ j, p j * w j = p i * w i + ∑ j ∈ univ.erase i, p j * w j :=
    (Finset.add_sum_erase univ (fun j => p j * w j) (Finset.mem_univ i)).symm
  have h2 : ∑ j ∈ univ.erase i, p j * w j = ∑ j ∈ univ.erase i, p j :=
    Finset.sum_congr rfl fun j hj => by rw [hw j (Finset.ne_of_mem_erase hj), mul_one]
  rw [h1, h2]

theorem sum_split [DecidableEq ι] (p : ι → ℝ) (i : ι) :
    ∑ j, p j = p i + ∑ j ∈ univ.erase i, p j :=
  (Finset.add_sum_erase univ (fun j => p j) (Finset.mem_univ i)).symm

/-- **ODDS-2, exact.** With local factor `w i` at option `i` and 1 at every other option, and
`R = Σ_{j≠i} p j`: `odds − flat odds = p i R (w i − 1) / ((p i w i + R)(p i + R))`. -/
theorem curved_odds_sub_flat [DecidableEq ι] (p w : ι → ℝ) (i : ι) (hp : 0 < p i)
    (hR : 0 < ∑ j ∈ univ.erase i, p j) (hwi : 0 < w i) (hw : ∀ j, j ≠ i → w j = 1) :
    odds p w i - p i / ∑ j, p j =
      p i * (∑ j ∈ univ.erase i, p j) * (w i - 1) /
        ((p i * w i + ∑ j ∈ univ.erase i, p j) * (p i + ∑ j ∈ univ.erase i, p j)) := by
  unfold odds
  rw [sum_mul_split p w i hw, sum_split p i]
  have h1 : 0 < p i * w i + ∑ j ∈ univ.erase i, p j := by have := mul_pos hp hwi; linarith
  have h2 : 0 < p i + ∑ j ∈ univ.erase i, p j := by linarith
  rw [div_sub_div _ _ h1.ne' h2.ne']
  congr 1
  ring

/-- **ODDS-2.** Where the local factor is greater than 1 at option `i` (more physical volume than
the flat map) and 1 elsewhere, the odds of option `i` are strictly greater than its flat odds,
whenever the wave has a share at `i` and elsewhere. -/
theorem curved_odds_gt_flat [DecidableEq ι] (p w : ι → ℝ) (i : ι) (hp : 0 < p i)
    (hR : 0 < ∑ j ∈ univ.erase i, p j) (hwi : 1 < w i) (hw : ∀ j, j ≠ i → w j = 1) :
    p i / ∑ j, p j < odds p w i := by
  have h := curved_odds_sub_flat p w i hp hR (by linarith) hw
  have hpos : 0 < p i * (∑ j ∈ univ.erase i, p j) * (w i - 1) /
      ((p i * w i + ∑ j ∈ univ.erase i, p j) * (p i + ∑ j ∈ univ.erase i, p j)) := by
    have := mul_pos hp (by linarith : (0 : ℝ) < w i)
    apply div_pos
    · exact mul_pos (mul_pos hp hR) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  linarith

/-- **ODDS-2, the odds rise with the local factor.** With the local factor 1 at every other
option, a larger factor at `i` gives strictly greater odds at `i`. -/
theorem curved_odds_strictMono [DecidableEq ι] (p w w' : ι → ℝ) (i : ι) (hp : 0 < p i)
    (hR : 0 < ∑ j ∈ univ.erase i, p j) (hwi : 0 < w i) (hlt : w i < w' i)
    (hw : ∀ j, j ≠ i → w j = 1) (hw' : ∀ j, j ≠ i → w' j = 1) :
    odds p w i < odds p w' i := by
  unfold odds
  rw [sum_mul_split p w i hw, sum_mul_split p w' i hw']
  have h1 : 0 < p i * w i + ∑ j ∈ univ.erase i, p j := by have := mul_pos hp hwi; linarith
  have h2 : 0 < p i * w' i + ∑ j ∈ univ.erase i, p j := by
    have := mul_pos hp (hwi.trans hlt); linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos (mul_pos hp hR) (sub_pos.mpr hlt)]

/-- **ODDS-2 for a curved region.** A set `S` of options with local factor `k > 1`, and factor 1
elsewhere: the odds of `S` are strictly greater than its flat share, when the wave has a share in
`S` and outside it. -/
theorem curved_region_odds_gt_flat [DecidableEq ι] (p w : ι → ℝ) (S : Finset ι) (k : ℝ)
    (hk : 1 < k) (hw : ∀ j, w j = if j ∈ S then k else 1)
    (hS : 0 < ∑ j ∈ S, p j) (hSc : 0 < ∑ j ∈ univ \ S, p j) :
    (∑ j ∈ S, p j) / ∑ j, p j < ∑ j ∈ S, odds p w j := by
  have hT : ∑ j, p j * w j = ∑ j ∈ univ \ S, p j * w j + ∑ j ∈ S, p j * w j :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have hP : ∑ j, p j = ∑ j ∈ univ \ S, p j + ∑ j ∈ S, p j :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have hin : ∑ j ∈ S, p j * w j = k * ∑ j ∈ S, p j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hw j]; simp only [hj, ↓reduceIte]; ring
  have hout : ∑ j ∈ univ \ S, p j * w j = ∑ j ∈ univ \ S, p j :=
    Finset.sum_congr rfl fun j hj => by
      rw [hw j]; simp only [(Finset.mem_sdiff.mp hj).2, ↓reduceIte, mul_one]
  have hodds : ∑ j ∈ S, odds p w j = (∑ j ∈ S, p j * w j) / ∑ j, p j * w j := by
    unfold odds; rw [Finset.sum_div]
  rw [hodds, hT, hP, hin, hout]
  have hkA : 0 < k * ∑ j ∈ S, p j := mul_pos (by linarith) hS
  have h1 : 0 < ∑ j ∈ univ \ S, p j + k * ∑ j ∈ S, p j := by linarith
  have h2 : 0 < ∑ j ∈ univ \ S, p j + ∑ j ∈ S, p j := by linarith
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith [mul_pos (mul_pos hS hSc) (sub_pos.mpr hk)]

/-! ## 3. ODDS-3: the odds move the centre toward the larger local factor

Restated from `Forces.Shared.CollapseOffset` (file `CollapseOffset.lean`,
another Lean project) and proved again here; "weight" there is the local
factor `w` here. -/

/-- The centre of the odds on the grid: the mean place under the odds `p i * w i`. -/
noncomputable def centre (p w x : ι → ℝ) : ℝ := (∑ i, p i * w i * x i) / ∑ i, p i * w i

/-- The centre is the mean of the places under the odds of ODDS-1. -/
theorem centre_eq_odds_mean (p w x : ι → ℝ) : centre p w x = ∑ i, odds p w i * x i := by
  unfold centre odds
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The offset of the odds' centre from the wave's centre `c` (CollapseOffset's `offset_eq`). -/
theorem offset_eq (p w x : ι → ℝ) (c : ℝ) (hpos : 0 < ∑ i, p i * w i) :
    centre p w x - c = (∑ i, p i * w i * (x i - c)) / ∑ i, p i * w i := by
  unfold centre
  have hne : (∑ i, p i * w i) ≠ 0 := ne_of_gt hpos
  rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A wave symmetric about `c`: a pairing `σ` sends each place to its mirror image and keeps the
shares (CollapseOffset's `Symmetric`). -/
structure MirrorSymmetric (p x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι) : Prop where
  mirror : ∀ i, x (σ i) - c = -(x i - c)
  same : ∀ i, p (σ i) = p i

/-- The pairing identity (CollapseOffset's `twice_sum`). -/
theorem twice_sum (p w x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι) (h : MirrorSymmetric p x c σ) :
    2 * ∑ i, p i * w i * (x i - c) = ∑ i, p i * (w i - w (σ i)) * (x i - c) := by
  have hre : ∑ i, p i * w i * (x i - c) = ∑ i, p (σ i) * w (σ i) * (x (σ i) - c) :=
    (Equiv.sum_comp σ (fun i => p i * w i * (x i - c))).symm
  have hre' : ∑ i, p (σ i) * w (σ i) * (x (σ i) - c) = -∑ i, p i * w (σ i) * (x i - c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.mirror i, h.same i]
    ring
  have : 2 * ∑ i, p i * w i * (x i - c)
      = ∑ i, p i * w i * (x i - c) - ∑ i, p i * w (σ i) * (x i - c) := by
    linarith [hre, hre']
  rw [this, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Each mirror pair's term is nonnegative when the local factor never decreases toward larger
`x`. -/
theorem pair_term_nonneg (p w x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι)
    (h : MirrorSymmetric p x c σ) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, x i ≤ x j → w i ≤ w j)
    (i : ι) : 0 ≤ p i * (w i - w (σ i)) * (x i - c) := by
  have hm := h.mirror i
  rcases le_total c (x i) with hc | hc
  · have hle : x (σ i) ≤ x i := by linarith
    have := hw _ _ hle
    have h1 : 0 ≤ w i - w (σ i) := by linarith
    have h3 : 0 ≤ x i - c := by linarith
    exact mul_nonneg (mul_nonneg (hp i) h1) h3
  · have hle : x i ≤ x (σ i) := by linarith
    have := hw _ _ hle
    have h1 : w i - w (σ i) ≤ 0 := by linarith
    have h3 : x i - c ≤ 0 := by linarith
    exact mul_nonneg (hp i) (mul_nonneg_of_nonpos_of_nonpos h1 h3) |>.trans_eq (by ring)

/-- **ODDS-3, no curvature, no offset** (CollapseOffset's `no_overlap_no_force`). With the same
local factor everywhere, the centre of the odds is the wave's centre, for every wave symmetric
about it. -/
theorem no_curvature_no_offset (p x : ι → ℝ) (c k : ℝ) (σ : Equiv.Perm ι)
    (h : MirrorSymmetric p x c σ) (hpos : 0 < ∑ i, p i * k) :
    centre p (fun _ => k) x - c = 0 := by
  rw [offset_eq p (fun _ => k) x c hpos]
  have h2 := twice_sum p (fun _ => k) x c σ h
  simp only [sub_self, mul_zero, zero_mul, Finset.sum_const_zero] at h2
  have h0 : ∑ i, p i * k * (x i - c) = 0 := by linarith
  rw [h0, zero_div]

/-- **ODDS-3, the odds favour the larger local factor** (CollapseOffset's
`favours_higher_weight`). If the local factor never decreases toward larger `x`, the centre of the
odds is at or beyond the wave's centre, on the side of the larger factor. -/
theorem favours_higher_factor (p w x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι)
    (h : MirrorSymmetric p x c σ) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ i j, x i ≤ x j → w i ≤ w j) (hpos : 0 < ∑ i, p i * w i) :
    0 ≤ centre p w x - c := by
  rw [offset_eq p w x c hpos]
  refine div_nonneg ?_ hpos.le
  have h2 := twice_sum p w x c σ h
  have hsum : 0 ≤ ∑ i, p i * (w i - w (σ i)) * (x i - c) :=
    Finset.sum_nonneg fun i _ => pair_term_nonneg p w x c σ h hp hw i
  linarith

/-- **ODDS-3, strict.** If moreover some place `k` right of the centre carries a share and a
strictly larger local factor than its mirror image, the centre of the odds is strictly on the side
of the larger factor. -/
theorem favours_higher_factor_strict (p w x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι)
    (h : MirrorSymmetric p x c σ) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ i j, x i ≤ x j → w i ≤ w j) (hpos : 0 < ∑ i, p i * w i)
    (k : ι) (hk : 0 < p k) (hxk : c < x k) (hwk : w (σ k) < w k) :
    0 < centre p w x - c := by
  rw [offset_eq p w x c hpos]
  refine div_pos ?_ hpos
  have h2 := twice_sum p w x c σ h
  have hk' : 0 < p k * (w k - w (σ k)) * (x k - c) :=
    mul_pos (mul_pos hk (sub_pos.mpr hwk)) (sub_pos.mpr hxk)
  have hsum : 0 < ∑ i, p i * (w i - w (σ i)) * (x i - c) :=
    Finset.sum_pos' (fun i _ => pair_term_nonneg p w x c σ h hp hw i)
      ⟨k, Finset.mem_univ k, hk'⟩
  linarith

/-- **Two halves, exact** (CollapseOffset's `two_point_offset`): halves at `c − a` and `c + a`
with local factors `wm` and `wp` put the centre at `c + a(wp − wm)/(wp + wm)`. -/
theorem two_point_offset (c a wm wp : ℝ) (hpos : 0 < wm + wp) :
    (wm * (c - a) + wp * (c + a)) / (wm + wp) - c = a * (wp - wm) / (wm + wp) := by
  have hne : wm + wp ≠ 0 := ne_of_gt hpos
  field_simp
  ring

/-! ## 4. ODDS-4: gravity's local factor from the held rulers -/

/-- On the held rulers the local factor is `1/f`, place by place. -/
theorem held_odds_eq_clock_odds (Fv : ι → ℝ) (n : ι → Proofs.FieldEquations.E3)
    (hF : ∀ j, 0 < Fv j) (hn : ∀ j, ∑ k, n j k ^ 2 = 1) :
    (fun j => Real.sqrt (Proofs.FieldEquations.heldMetric (Fv j) (n j)).det) =
      fun j => 1 / Real.sqrt (Fv j) := by
  funext j
  exact held_volume_factor (Fv j) (n j) (hF j) (hn j)

/-- **ODDS-4, the slower clock has the greater odds.** With the local factor `1/f`, a place whose
clock is slower than the far clock (`f i < 1`), the clock at the far rate elsewhere, has odds
strictly greater than its flat odds. -/
theorem slower_clock_greater_odds [DecidableEq ι] (p f : ι → ℝ) (i : ι) (hp : 0 < p i)
    (hR : 0 < ∑ j ∈ univ.erase i, p j) (hfi : 0 < f i) (hslow : f i < 1)
    (hflat : ∀ j, j ≠ i → f j = 1) :
    p i / ∑ j, p j < odds p (fun j => 1 / f j) i :=
  curved_odds_gt_flat p _ i hp hR (one_lt_one_div hfi hslow)
    (fun j hj => by simp [hflat j hj])

/-- **ODDS-4, the odds rise as the clock slows.** -/
theorem slower_clock_odds_rise [DecidableEq ι] (p f f' : ι → ℝ) (i : ι) (hp : 0 < p i)
    (hR : 0 < ∑ j ∈ univ.erase i, p j) (hfi' : 0 < f' i) (hlt : f' i < f i)
    (hflat : ∀ j, j ≠ i → f j = 1) (hflat' : ∀ j, j ≠ i → f' j = 1) :
    odds p (fun j => 1 / f j) i < odds p (fun j => 1 / f' j) i :=
  curved_odds_strictMono p _ _ i hp hR (one_div_pos.mpr (hfi'.trans hlt))
    (one_div_lt_one_div_of_lt hfi' hlt) (fun j hj => by simp [hflat j hj])
    (fun j hj => by simp [hflat' j hj])

/-- **ODDS-4 on the held rulers.** With the local factor `√det h` of the held rulers (CS-P15) at
each option, a place where `F = f² < 1` (a slower clock), with `F = 1` elsewhere, has odds strictly
greater than its flat odds. -/
theorem held_rulers_favour_slower_clock [DecidableEq ι] (p Fv : ι → ℝ)
    (n : ι → Proofs.FieldEquations.E3) (hF : ∀ j, 0 < Fv j) (hn : ∀ j, ∑ k, n j k ^ 2 = 1)
    (i : ι) (hp : 0 < p i) (hR : 0 < ∑ j ∈ univ.erase i, p j) (hslow : Fv i < 1)
    (hflat : ∀ j, j ≠ i → Fv j = 1) :
    p i / ∑ j, p j <
      odds p (fun j => Real.sqrt (Proofs.FieldEquations.heldMetric (Fv j) (n j)).det) i := by
  rw [held_odds_eq_clock_odds Fv n hF hn]
  have hs : Real.sqrt (Fv i) < 1 := by
    have := Real.sqrt_lt_sqrt (hF i).le hslow
    rwa [Real.sqrt_one] at this
  exact slower_clock_greater_odds p (fun j => Real.sqrt (Fv j)) i hp hR
    (Real.sqrt_pos.mpr (hF i)) hs (fun j hj => by simp [hflat j hj])

/-- The one-body clock `f = √(1 − L/r)` does not decrease outward, outside `L`. -/
theorem fdrClock_le (S : Setting) {r₁ r₂ : ℝ} (h₁ : S.L < r₁) (h12 : r₁ ≤ r₂) :
    fdrClock S r₁ ≤ fdrClock S r₂ := by
  have hL := L_pos S
  have hr1 : 0 < r₁ := hL.trans h₁
  unfold fdrClock
  apply Real.sqrt_le_sqrt
  have : S.L / r₂ ≤ S.L / r₁ := div_le_div_of_nonneg_left hL.le hr1 h12
  linarith

/-- The one-body clock increases strictly outward, outside `L`. -/
theorem fdrClock_lt (S : Setting) {r₁ r₂ : ℝ} (h₁ : S.L < r₁) (h12 : r₁ < r₂) :
    fdrClock S r₁ < fdrClock S r₂ := by
  have hL := L_pos S
  have hr1 : 0 < r₁ := hL.trans h₁
  unfold fdrClock
  apply Real.sqrt_lt_sqrt
  · rw [sub_nonneg, div_le_one hr1]; exact h₁.le
  · have : S.L / r₂ < S.L / r₁ := div_lt_div_of_pos_left hL hr1 h12
    linarith

/-- **ODDS-4, the offset points toward the body.** One body at grid position `X`, beyond every
place of the wave on the line through it (each place outside `L`), with the local factor
`1/f = 1/√(1 − L/r)` of the held rulers at distance `r = X − x`: the centre of the odds is at or
beyond the wave's centre, on the body's side. -/
theorem offset_toward_body (S : Setting) (X : ℝ) (p x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι)
    (h : MirrorSymmetric p x c σ) (hp : ∀ i, 0 ≤ p i) (hout : ∀ i, S.L < X - x i)
    (hpos : 0 < ∑ i, p i * (1 / fdrClock S (X - x i))) :
    0 ≤ centre p (fun i => 1 / fdrClock S (X - x i)) x - c := by
  refine favours_higher_factor p (fun i => 1 / fdrClock S (X - x i)) x c σ h hp ?_ hpos
  intro i j hij
  have hfj := Proofs.FieldEquations.fdrClock_pos S _ (hout j)
  exact one_div_le_one_div_of_le hfj (fdrClock_le S (hout j) (by linarith))

/-- **ODDS-4, strictly toward the body**, when some place right of the centre carries a share. -/
theorem offset_toward_body_strict (S : Setting) (X : ℝ) (p x : ι → ℝ) (c : ℝ)
    (σ : Equiv.Perm ι) (h : MirrorSymmetric p x c σ) (hp : ∀ i, 0 ≤ p i)
    (hout : ∀ i, S.L < X - x i) (hpos : 0 < ∑ i, p i * (1 / fdrClock S (X - x i)))
    (k : ι) (hk : 0 < p k) (hxk : c < x k) :
    0 < centre p (fun i => 1 / fdrClock S (X - x i)) x - c := by
  have hw : ∀ i j, x i ≤ x j →
      (fun i => 1 / fdrClock S (X - x i)) i ≤ (fun i => 1 / fdrClock S (X - x i)) j := by
    intro i j hij
    have hfj := Proofs.FieldEquations.fdrClock_pos S _ (hout j)
    exact one_div_le_one_div_of_le hfj (fdrClock_le S (hout j) (by linarith))
  have hwk : (fun i => 1 / fdrClock S (X - x i)) (σ k) <
      (fun i => 1 / fdrClock S (X - x i)) k := by
    have hm := h.mirror k
    have hfk := Proofs.FieldEquations.fdrClock_pos S _ (hout k)
    exact one_div_lt_one_div_of_lt hfk (fdrClock_lt S (hout k) (by linarith))
  exact favours_higher_factor_strict p _ x c σ h hp hw hpos k hk hxk hwk

/-! ## 5. ODDS-5: from the offset toward an acceleration, as far as it goes -/

/-- **Two halves with the clock's local factor, exact.** With local factors `1/fm` and `1/fp` at
`c − a` and `c + a`, the offset is `a (fm − fp)/(fm + fp)`: toward the slower clock. -/
theorem two_point_offset_clock (c a fm fp : ℝ) (hm : 0 < fm) (hp : 0 < fp) :
    ((1 / fm) * (c - a) + (1 / fp) * (c + a)) / ((1 / fm) + (1 / fp)) - c =
      a * (fm - fp) / (fm + fp) := by
  rw [two_point_offset c a (1 / fm) (1 / fp) (add_pos (one_div_pos.mpr hm) (one_div_pos.mpr hp))]
  field_simp
  ring

/-- The slope of `w` along the line `s ↦ c + s u`, at `s → 0`. Mathematics. -/
theorem slope_along (w : ℝ → ℝ) (w' c u : ℝ) (hw : HasDerivAt w w' c) :
    Tendsto (fun s => (w (c + s * u) - w c) / s) (𝓝[≠] 0) (𝓝 (u * w')) := by
  have hin : HasDerivAt (fun s : ℝ => c + s * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add c
  have hw0 : HasDerivAt w w' (c + 0 * u) := by simpa using hw
  have hcomp := hw0.comp (0 : ℝ) hin
  rw [hasDerivAt_iff_tendsto_slope_zero] at hcomp
  rw [mul_comm u w']
  refine Tendsto.congr (fun s => ?_) hcomp
  simp only [Function.comp_apply, zero_add, zero_mul, add_zero, smul_eq_mul]
  rw [div_eq_inv_mul]

/-- The value of `w` along the line `s ↦ c + s u`, at `s → 0`. Mathematics. -/
theorem value_along (w : ℝ → ℝ) (w' c u : ℝ) (hw : HasDerivAt w w' c) :
    Tendsto (fun s => w (c + s * u)) (𝓝[≠] 0) (𝓝 (w c)) := by
  have hin : Tendsto (fun s : ℝ => c + s * u) (𝓝 0) (𝓝 c) := by
    have h : Continuous (fun s : ℝ => c + s * u) := by fun_prop
    simpa using h.tendsto 0
  exact (hw.continuousAt.tendsto.comp hin).mono_left nhdsWithin_le_nhds

/-- **ODDS-5 (a), the first-order offset, for any finite wave.** Places `c + s uᵢ` with shares
`pᵢ` and centre `c` (`Σ pᵢ uᵢ = 0`), local factor `w` differentiable at `c` with `w c > 0`. As the
spread shrinks (`s → 0`), offset/s² tends to `(Σ pᵢ uᵢ²/Σ pᵢ) · w′(c)/w(c)`: the spread squared
times the slope of `ln w`. Mathematics. -/
theorem offset_first_order (p u : ι → ℝ) (c w' : ℝ) (w : ℝ → ℝ) (hw : HasDerivAt w w' c)
    (hwc : 0 < w c) (hP : 0 < ∑ i, p i) (hcentre : ∑ i, p i * u i = 0) :
    Tendsto (fun s => (centre p (fun i => w (c + s * u i)) (fun i => c + s * u i) - c) / s ^ 2)
      (𝓝[≠] 0) (𝓝 ((∑ i, p i * u i ^ 2) / (∑ i, p i) * (w' / w c))) := by
  have hNlim : Tendsto (fun s => ∑ i, p i * u i * ((w (c + s * u i) - w c) / s)) (𝓝[≠] 0)
      (𝓝 (∑ i, p i * u i * (u i * w'))) :=
    tendsto_finsetSum _ fun i _ => (slope_along w w' c (u i) hw).const_mul (p i * u i)
  have hDlim : Tendsto (fun s => ∑ i, p i * w (c + s * u i)) (𝓝[≠] 0)
      (𝓝 (∑ i, p i * w c)) :=
    tendsto_finsetSum _ fun i _ => (value_along w w' c (u i) hw).const_mul (p i)
  have hD : (0 : ℝ) < ∑ i, p i * w c := by rw [← Finset.sum_mul]; exact mul_pos hP hwc
  have hval : (∑ i, p i * u i * (u i * w')) / (∑ i, p i * w c) =
      (∑ i, p i * u i ^ 2) / (∑ i, p i) * (w' / w c) := by
    have e1 : ∑ i, p i * u i * (u i * w') = (∑ i, p i * u i ^ 2) * w' := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, ← Finset.sum_mul, mul_div_mul_comm]
  have hlim := hNlim.div hDlim hD.ne'
  rw [hval] at hlim
  refine hlim.congr' ?_
  have hDev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < ∑ i, p i * w (c + s * u i) :=
    hDlim.eventually (lt_mem_nhds hD)
  filter_upwards [hDev, self_mem_nhdsWithin] with s hs hs0
  have hs0' : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs0
  rw [Pi.div_apply, offset_eq p (fun i => w (c + s * u i)) (fun i => c + s * u i) c hs]
  have e1 : ∑ i, p i * u i * ((w (c + s * u i) - w c) / s) =
      (∑ i, p i * w (c + s * u i) * u i) / s := by
    rw [eq_div_iff hs0', Finset.sum_mul]
    have hterm : ∀ i, p i * u i * ((w (c + s * u i) - w c) / s) * s =
        p i * w (c + s * u i) * u i - w c * (p i * u i) := by
      intro i
      rw [mul_assoc, div_mul_cancel₀ _ hs0']
      ring
    simp only [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcentre, mul_zero, sub_zero]
  have e2 : ∑ i, p i * w (c + s * u i) * (c + s * u i - c) =
      s * ∑ i, p i * w (c + s * u i) * u i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  have hD' := hs.ne'
  field_simp

/-- **ODDS-5 (b), the first-order offset with the clock's local factor `w = 1/f`.** Offset/s²
tends to `−(Σ pᵢ uᵢ²/Σ pᵢ) · f′(c)/f(c)`: the spread squared times `−(ln f)′`, toward the slower
clock. Mathematics. -/
theorem offset_first_order_clock (p u : ι → ℝ) (c f' : ℝ) (f : ℝ → ℝ) (hf : HasDerivAt f f' c)
    (hfc : 0 < f c) (hP : 0 < ∑ i, p i) (hcentre : ∑ i, p i * u i = 0) :
    Tendsto (fun s =>
        (centre p (fun i => 1 / f (c + s * u i)) (fun i => c + s * u i) - c) / s ^ 2)
      (𝓝[≠] 0) (𝓝 (-((∑ i, p i * u i ^ 2) / (∑ i, p i) * (f' / f c)))) := by
  have hw : HasDerivAt (fun x => 1 / f x) (-f' / f c ^ 2) c := by
    have h0 := (hasDerivAt_const c (1 : ℝ)).div hf hfc.ne'
    convert h0 using 1
    ring
  have h := offset_first_order p u c (-f' / f c ^ 2) (fun x => 1 / f x) hw
    (one_div_pos.mpr hfc) hP hcentre
  have e : (∑ i, p i * u i ^ 2) / (∑ i, p i) * ((-f' / f c ^ 2) / (1 / f c)) =
      -((∑ i, p i * u i ^ 2) / (∑ i, p i) * (f' / f c)) := by
    have hfc' := hfc.ne'
    have hP' := hP.ne'
    field_simp
  rw [← e]
  exact h

/-- **ODDS-5 (c), the candidates' algebra.** If the offset per collapse is an acceleration times
the tick squared (P-TICK2, UNTRACED) and the spread is `C τ` (P-SPREAD-TICK, UNTRACED; msg_860
HINT), the acceleration is `C² · offset / spread²`. -/
theorem acc_of_candidates (offset spread τ C acc : ℝ) (hC : C ≠ 0)
    (htick : acc = offset / τ ^ 2) (hspread : spread ^ 2 = C ^ 2 * τ ^ 2) :
    acc = C ^ 2 * offset / spread ^ 2 := by
  rw [htick, hspread, mul_div_mul_left _ _ (pow_ne_zero 2 hC)]

/-- **ODDS-5 (d), the candidates on the grid.** `C² · offset/(s² · spread²)` (the acceleration of
`acc_of_candidates`, offset and spread read on the grid) tends to `−C² f′(c)/f(c)`, for every wave
shape. -/
theorem acceleration_candidate_grid (p u : ι → ℝ) (c f' C : ℝ) (f : ℝ → ℝ)
    (hf : HasDerivAt f f' c) (hfc : 0 < f c) (hP : 0 < ∑ i, p i)
    (hcentre : ∑ i, p i * u i = 0) (hσ : 0 < ∑ i, p i * u i ^ 2) :
    Tendsto (fun s =>
        C ^ 2 * (centre p (fun i => 1 / f (c + s * u i)) (fun i => c + s * u i) - c) /
          (s ^ 2 * ((∑ i, p i * u i ^ 2) / ∑ i, p i)))
      (𝓝[≠] 0) (𝓝 (-(C ^ 2 * (f' / f c)))) := by
  have hσ2 : 0 < (∑ i, p i * u i ^ 2) / ∑ i, p i := div_pos hσ hP
  have h := (offset_first_order_clock p u c f' f hf hfc hP hcentre).const_mul
    (C ^ 2 / ((∑ i, p i * u i ^ 2) / ∑ i, p i))
  have hlim : C ^ 2 / ((∑ i, p i * u i ^ 2) / ∑ i, p i) *
      -((∑ i, p i * u i ^ 2) / (∑ i, p i) * (f' / f c)) = -(C ^ 2 * (f' / f c)) := by
    calc C ^ 2 / ((∑ i, p i * u i ^ 2) / ∑ i, p i) *
          -((∑ i, p i * u i ^ 2) / (∑ i, p i) * (f' / f c))
        = -(C ^ 2 / ((∑ i, p i * u i ^ 2) / ∑ i, p i) * ((∑ i, p i * u i ^ 2) / ∑ i, p i) *
            (f' / f c)) := by ring
      _ = -(C ^ 2 * (f' / f c)) := by rw [div_mul_cancel₀ _ hσ2.ne']
  rw [hlim] at h
  refine Tendsto.congr (fun s => ?_) h
  rw [div_mul_div_comm, mul_comm ((∑ i, p i * u i ^ 2) / ∑ i, p i)]

/-- The held-ruler reading, algebra: `C² (D/F) / (Y/F²) = F · (C² D / Y)` for `F ≠ 0`. -/
theorem held_reading_identity (C D Y F : ℝ) (hF : F ≠ 0) :
    C ^ 2 * (D / F) / (Y / F ^ 2) = F * (C ^ 2 * D / Y) := by
  rw [div_div_eq_mul_div]
  have hDF : D / F * F = D := div_mul_cancel₀ D hF
  have e : C ^ 2 * (D / F) * F ^ 2 = F * (C ^ 2 * D) := by
    calc C ^ 2 * (D / F) * F ^ 2 = C ^ 2 * (D / F * F) * F := by ring
      _ = F * (C ^ 2 * D) := by rw [hDF]; ring
  rw [e, mul_div_assoc]

/-- **ODDS-5 (e), the candidates on the held ruler** (P-LOCAL-READ, UNTRACED: along the force the
held ruler reads a grid length `δx` as `δx/f`, so the offset is read as `offset/f(c)` and the
spread squared as `spread²/f(c)²`). The acceleration tends to `−C² f′(c)`, for every wave shape. -/
theorem acceleration_candidate_held (p u : ι → ℝ) (c f' C : ℝ) (f : ℝ → ℝ)
    (hf : HasDerivAt f f' c) (hfc : 0 < f c) (hP : 0 < ∑ i, p i)
    (hcentre : ∑ i, p i * u i = 0) (hσ : 0 < ∑ i, p i * u i ^ 2) :
    Tendsto (fun s =>
        C ^ 2 * ((centre p (fun i => 1 / f (c + s * u i)) (fun i => c + s * u i) - c) / f c) /
          (s ^ 2 * ((∑ i, p i * u i ^ 2) / ∑ i, p i) / f c ^ 2))
      (𝓝[≠] 0) (𝓝 (-(C ^ 2 * f'))) := by
  have h := (acceleration_candidate_grid p u c f' C f hf hfc hP hcentre hσ).const_mul (f c)
  have hlim : f c * -(C ^ 2 * (f' / f c)) = -(C ^ 2 * f') := by
    calc f c * -(C ^ 2 * (f' / f c)) = -(C ^ 2 * (f' / f c * f c)) := by ring
      _ = -(C ^ 2 * f') := by rw [div_mul_cancel₀ _ hfc.ne']
  rw [hlim] at h
  refine Tendsto.congr (fun s => ?_) h
  rw [held_reading_identity _ _ _ _ hfc.ne']

/-- **Premise 3's clock step on the held ruler** (OB-5's form: `d ln f/dx = (g/C²) · (1/f)`, the
held ruler along the force reading `dℓ = dx/f`) gives the holding acceleration `g = C² f′`. -/
theorem hold_of_clock_step (f : ℝ → ℝ) (c f' g C : ℝ) (hf : HasDerivAt f f' c) (hfc : 0 < f c)
    (hC : C ≠ 0) (hlog : HasDerivAt (fun x => Real.log (f x)) (g / C ^ 2 * (1 / f c)) c) :
    g = C ^ 2 * f' := by
  have h2 : HasDerivAt (fun x => Real.log (f x)) (f' / f c) c := hf.log hfc.ne'
  have heq := h2.unique hlog
  rw [div_eq_iff hfc.ne', mul_assoc, one_div_mul_cancel hfc.ne', mul_one] at heq
  rw [heq, mul_comm, div_mul_cancel₀ g (pow_ne_zero 2 hC)]

/-- **ODDS-5 (f), conditional on the candidates.** On P-TICK2, P-SPREAD-TICK and P-LOCAL-READ, at
first order in the spread, the acceleration toward the slower clock is `−g`, the holding
acceleration of premise 3, for every wave shape. -/
theorem acceleration_candidate_held_eq_hold (p u : ι → ℝ) (c f' C g : ℝ) (f : ℝ → ℝ)
    (hf : HasDerivAt f f' c) (hfc : 0 < f c) (hC : C ≠ 0) (hP : 0 < ∑ i, p i)
    (hcentre : ∑ i, p i * u i = 0) (hσ : 0 < ∑ i, p i * u i ^ 2)
    (hlog : HasDerivAt (fun x => Real.log (f x)) (g / C ^ 2 * (1 / f c)) c) :
    Tendsto (fun s =>
        C ^ 2 * ((centre p (fun i => 1 / f (c + s * u i)) (fun i => c + s * u i) - c) / f c) /
          (s ^ 2 * ((∑ i, p i * u i ^ 2) / ∑ i, p i) / f c ^ 2))
      (𝓝[≠] 0) (𝓝 (-g)) := by
  rw [hold_of_clock_step f c f' g C hf hfc hC hlog]
  exact acceleration_candidate_held p u c f' C f hf hfc hP hcentre hσ

/-! ## 6. The headline -/

/-- **ODDS, the headline: the collapse's odds are greater in curved space than in flat space.**
(1) On P-AA-SAMPLE the odds are the share of physical volume, `p i w i / Σ p j w j`, and in flat
space this is Appendix A's Born rule (`AA_2_11`); on the held rulers the local factor is `1/f`.
(2) Where the local factor exceeds 1 at an option and is 1 elsewhere, its odds are strictly
greater than its flat odds, and they rise with the factor. (3) The centre of the odds lies toward
the larger factor, and with the same factor everywhere there is no offset. (4) On the held rulers
the factor is `√det h = 1/f`: the slower clock has the greater odds, and around one body the
offset points toward the body. -/
theorem odds_greater_in_curved_space [DecidableEq ι] :
    -- ODDS-1
    (∀ (P vol p w : ι → ℝ) (V : ℝ), 0 < V → UniformPhysVolSampling P vol →
        PhysVolOfOption V p w vol → ∀ i, P i = odds p w i) ∧
    (∀ (P vol p v0 lam Fv : ι → ℝ) (n : ι → Proofs.FieldEquations.E3) (V : ℝ), 0 < V →
        (∀ i, 0 < lam i) → (∀ i, 0 < Fv i) → (∀ i, ∑ k, n i k ^ 2 = 1) →
        UniformPhysVolSampling P vol →
        (∀ i, vol i = Real.sqrt
          ((lam i ^ 2 • Proofs.FieldEquations.heldMetric (Fv i) (n i)).det) * v0 i) →
        (∀ i, lam i ^ 3 * v0 i = V * p i) →
        ∀ i, P i = odds p (fun j => 1 / Real.sqrt (Fv j)) i) ∧
    (∀ (V : ℝ) (ψ : GUT.E3 → ℂ) (B : Set GUT.E3), 0 < V → ∫ x, Complex.normSq (ψ x) = 1 →
        (∫ x in B, V * Complex.normSq (ψ x) * 1) / (∫ x, V * Complex.normSq (ψ x) * 1) =
          ∫ x in B, Complex.normSq (ψ x)) ∧
    -- ODDS-2
    (∀ (p w : ι → ℝ) (i : ι), 0 < p i → 0 < ∑ j ∈ univ.erase i, p j → 1 < w i →
        (∀ j, j ≠ i → w j = 1) → p i / ∑ j, p j < odds p w i) ∧
    (∀ (p w w' : ι → ℝ) (i : ι), 0 < p i → 0 < ∑ j ∈ univ.erase i, p j → 0 < w i →
        w i < w' i → (∀ j, j ≠ i → w j = 1) → (∀ j, j ≠ i → w' j = 1) →
        odds p w i < odds p w' i) ∧
    -- ODDS-3
    (∀ (p w x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι), MirrorSymmetric p x c σ →
        (∀ i, 0 ≤ p i) → (∀ i j, x i ≤ x j → w i ≤ w j) → 0 < ∑ i, p i * w i →
        0 ≤ centre p w x - c) ∧
    (∀ (p x : ι → ℝ) (c k : ℝ) (σ : Equiv.Perm ι), MirrorSymmetric p x c σ →
        0 < ∑ i, p i * k → centre p (fun _ => k) x - c = 0) ∧
    -- ODDS-4
    (∀ (Fv : ℝ) (n : Proofs.FieldEquations.E3), 0 < Fv → ∑ j, n j ^ 2 = 1 →
        Real.sqrt (Proofs.FieldEquations.heldMetric Fv n).det = 1 / Real.sqrt Fv) ∧
    (∀ (p Fv : ι → ℝ) (n : ι → Proofs.FieldEquations.E3) (i : ι), (∀ j, 0 < Fv j) →
        (∀ j, ∑ k, n j k ^ 2 = 1) → 0 < p i → 0 < ∑ j ∈ univ.erase i, p j → Fv i < 1 →
        (∀ j, j ≠ i → Fv j = 1) →
        p i / ∑ j, p j <
          odds p (fun j => Real.sqrt (Proofs.FieldEquations.heldMetric (Fv j) (n j)).det) i) ∧
    (∀ (S : Setting) (X : ℝ) (p x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι),
        MirrorSymmetric p x c σ → (∀ i, 0 ≤ p i) → (∀ i, S.L < X - x i) →
        0 < ∑ i, p i * (1 / fdrClock S (X - x i)) →
        0 ≤ centre p (fun i => 1 / fdrClock S (X - x i)) x - c) ∧
    (∀ (S : Setting) (X : ℝ) (p x : ι → ℝ) (c : ℝ) (σ : Equiv.Perm ι),
        MirrorSymmetric p x c σ → (∀ i, 0 ≤ p i) → (∀ i, S.L < X - x i) →
        0 < ∑ i, p i * (1 / fdrClock S (X - x i)) →
        ∀ k, 0 < p k → c < x k →
        0 < centre p (fun i => 1 / fdrClock S (X - x i)) x - c) :=
  ⟨fun P vol p w V hV hs hv => odds_eq_share_of_physical_volume P vol p w V hV hs hv,
    fun P vol p v0 lam Fv n V hV hlam hF hn hs hg hwv =>
      odds_from_held_geometry P vol p v0 lam Fv n V hV hlam hF hn hs hg hwv,
    fun V ψ B hV hn => (odds_region_flat V hV ψ B hn).1.trans (odds_region_flat V hV ψ B hn).2,
    fun p w i hp hR hwi hw => curved_odds_gt_flat p w i hp hR hwi hw,
    fun p w w' i hp hR hwi hlt hw hw' => curved_odds_strictMono p w w' i hp hR hwi hlt hw hw',
    fun p w x c σ h hp hw hpos => favours_higher_factor p w x c σ h hp hw hpos,
    fun p x c k σ h hpos => no_curvature_no_offset p x c k σ h hpos,
    fun Fv n hF hn => held_volume_factor Fv n hF hn,
    fun p Fv n i hF hn hp hR hslow hflat =>
      held_rulers_favour_slower_clock p Fv n hF hn i hp hR hslow hflat,
    fun S X p x c σ h hp hout hpos => offset_toward_body S X p x c σ h hp hout hpos,
    fun S X p x c σ h hp hout hpos k hk hxk =>
      offset_toward_body_strict S X p x c σ h hp hout hpos k hk hxk⟩

end Proofs.Odds

/-! ## Axioms of every theorem -/

#print axioms Proofs.Odds.odds_eq_share_of_physical_volume
#print axioms Proofs.Odds.iso_on_local_rulers
#print axioms Proofs.Odds.held_volume_factor
#print axioms Proofs.Odds.iso_on_held_rulers
#print axioms Proofs.Odds.odds_from_held_geometry
#print axioms Proofs.Odds.odds_region
#print axioms Proofs.Odds.odds_region_flat
#print axioms Proofs.Odds.odds_gt_flat_iff
#print axioms Proofs.Odds.sum_mul_split
#print axioms Proofs.Odds.sum_split
#print axioms Proofs.Odds.curved_odds_sub_flat
#print axioms Proofs.Odds.curved_odds_gt_flat
#print axioms Proofs.Odds.curved_odds_strictMono
#print axioms Proofs.Odds.curved_region_odds_gt_flat
#print axioms Proofs.Odds.centre_eq_odds_mean
#print axioms Proofs.Odds.offset_eq
#print axioms Proofs.Odds.twice_sum
#print axioms Proofs.Odds.pair_term_nonneg
#print axioms Proofs.Odds.no_curvature_no_offset
#print axioms Proofs.Odds.favours_higher_factor
#print axioms Proofs.Odds.favours_higher_factor_strict
#print axioms Proofs.Odds.two_point_offset
#print axioms Proofs.Odds.held_odds_eq_clock_odds
#print axioms Proofs.Odds.slower_clock_greater_odds
#print axioms Proofs.Odds.slower_clock_odds_rise
#print axioms Proofs.Odds.held_rulers_favour_slower_clock
#print axioms Proofs.Odds.fdrClock_le
#print axioms Proofs.Odds.fdrClock_lt
#print axioms Proofs.Odds.offset_toward_body
#print axioms Proofs.Odds.offset_toward_body_strict
#print axioms Proofs.Odds.two_point_offset_clock
#print axioms Proofs.Odds.slope_along
#print axioms Proofs.Odds.value_along
#print axioms Proofs.Odds.offset_first_order
#print axioms Proofs.Odds.offset_first_order_clock
#print axioms Proofs.Odds.acc_of_candidates
#print axioms Proofs.Odds.acceleration_candidate_grid
#print axioms Proofs.Odds.held_reading_identity
#print axioms Proofs.Odds.acceleration_candidate_held
#print axioms Proofs.Odds.hold_of_clock_step
#print axioms Proofs.Odds.acceleration_candidate_held_eq_hold
#print axioms Proofs.Odds.odds_greater_in_curved_space
