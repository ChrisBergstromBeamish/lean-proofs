import Mathlib
import Proofs.General.CausalBoundary
import Proofs.General.Circumstances

/-!
# General/Merge: the step that merges the observers' own surfaces into one, stated exactly

Module `Proofs.General.Merge` (the document "Each Observer Has Its Own Causal Boundary", folder
`doc8`; 4 December 2026). Imports Mathlib, `Proofs.General.CausalBoundary` (`lengthOf`,
`own_length_surface_of_every_observer`) and `Proofs.General.Circumstances` (`ConservedAmong`,
`conservedAmong_fixed_iff`). It cannot stand in `CausalBoundary.lean`: `Circumstances.lean` imports
`Motion`, which imports `Scale`, which imports `CausalBoundary`. No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The derivation: `GR-Dec 3\doc8\derive\OWN_BOUNDARY.md`, section G2 (the theorem MERGE) and G1 (the
condition at an observer's own place), as corrected by its independent check
`GR-Dec 3\reviews\CHECK-OWNB.md` (K2: the exponent `j` of (M4) for every `j`; K4: P12 named for the
observer in motion; K11: (M1) and (M5) called, not proved again). The deriver's scratch is
`doc8\derive\scripts\scratch_Merge.lean`; its names are kept.

## The claims

* **`merge_of_own_surfaces`** (MERGE, (M1) to (M5)). For every index set of observers, each with
  its clock rate `f_i > 0` in A's units (for an observer in motion `f/γ`, `moving_observer_reads`),
  every amount inside and every area radius: (M1) the bridge's factors cancel; (M2) two observers
  have the same condition for every amount inside and every area radius exactly when
  `α_i/φ_i = α_j/φ_j`, and an observer has the condition `R ≤ 2G·𝓜_in/C²` exactly when `α_i = φ_i`;
  (M3) with A3.3's amount (`α = 1/f`) and the bridge's lengths (`φ = 1`), the same condition exactly
  when the clock rates agree, the condition `R ≤ 2G·𝓜_in/C²` exactly when the clock rate is 1;
  (M4) with law (T) on the surface and the holding acceleration brought in as `ā·f_x/(f_i·φ_i^j)`,
  for every exponent `j`, `G_i = G·φ_i^(2−j)`, and for every `j ≠ 2`, `G_i = G` exactly when
  `φ_i = 1`; (M5) the one fixed number in every member's law, for the region's amount, conserved
  exactly where every clock rate is 1.
* **`own_surfaces_one_iff_fdr_zero`** (MERGE (M6)). Observers on platforms at the two ends of a
  path at a moment with the clock step have the same condition for every amount and radius exactly
  when the integral of f · dr along the path is zero.
* **`own_surface_at_own_place`** (MERGE (M7)). The condition at an observer's own place,
  `f_O/f_x ≤ 2ā·R/C²`, and for `f_O = f_x/γ`, `1/γ ≤ 2ā·R/C²`.

`lengthOf_eq`, `k_pos`, `same_condition_iff`, `cond_platform_iff` are steps inside them.

## The premise of general relativity they touch

The step by which general relativity merges the observers' different surfaces into one: one
causal boundary shared by every observer. (M2) shows that one surface for all is exactly the
statement that `α_i/φ_i` is the same for every observer, and the surface `R ≤ 2G·𝓜_in/C²` for all
exactly the statement `α_i = φ_i`: statements about how two readings, the amount and the length,
enter each observer's account, by which one observer's number is carried to every other; (M3) and (M6) show that A3.3 with the bridge's lengths gives one surface exactly where the
clock rates agree, that is exactly where the integral of f · dr between the observers is zero;
(M4) and (M5) show what each form of the merge costs elsewhere: a `G` that is not the one `G` in
the law of an observer whose clock rate is not 1 (for every `j ≠ 2`; for `j = 2` form (a) costs no
`G` and conflicts only with the bridge's B6, a DEFINITION), or the one fixed number in
every observer's law, which is not conserved where a clock rate is not 1.

## The class, and the labels

Every setting (`G > 0`, `C > 0`), every index set of observers (any number, at any places, on
platforms or in any motion), every positive clock rate and every positive factor, every amount and
every area radius, every real normed space of places and every path at a moment. No body, centre,
shape, number of bodies, chosen clock, power or special place is in a hypothesis.
There is no difference between inside and outside `L`. Labels: A3.3 (DEFINITION) for `α = 1/f`; the bridge's
B6 (DEFINITION of what A3.2 converts) for `φ = 1`; law (T) on the surface (DERIVED in
`LAW_DERIVATION.md` D0-S from H-P, HINT, and the law at infinite distance, OBSERVED) for (M4) and
(M7); the clock step (DERIVED from A3.1 and A3.2, `clockStep_from_conservation`) for (M6); P12
(UNTRACED: for an observer in motion, the area radius of a surface at another place enters its
account with no factor) where (M3), (M6) or (M7) is read for an observer in motion; the factor
`φ_i^(−j)` on the holding acceleration in (M4) (HYPOTHESIS, quantified over every real `j`: how an
acceleration enters an account whose lengths take a factor is not derived); P11 (HINT: the
surface is the observer's causal boundary) only for reading these statements as statements about
causal boundaries; every equation holds without it.
-/

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.CausalBoundary

namespace Proofs.General.Merge

/-- A step: `lengthOf S m = (2G/C²)·m`, the factor written once. Mathematics. -/
theorem lengthOf_eq (S : Setting) (m : ℝ) : lengthOf S m = (2 * S.G / S.c ^ 2) * m := by
  unfold lengthOf; ring

/-- A step: `2G/C² > 0`. Mathematics. -/
theorem k_pos (S : Setting) : 0 < 2 * S.G / S.c ^ 2 := by
  have := S.hG; have := S.hc; positivity

/-- A step: two thresholds `k·M·a` and `k·M·b` (`k, a, b > 0`) give the same condition for every
positive amount `M` and radius `R` exactly when `a = b`. Mathematics. -/
theorem same_condition_iff (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    (∀ Min R : ℝ, 0 < Min → 0 < R → (R ≤ k * Min * a ↔ R ≤ k * Min * b)) ↔ a = b := by
  constructor
  · intro h
    have h1 := (h 1 (k * a) one_pos (by positivity)).1 (by simp)
    have h2 := (h 1 (k * b) one_pos (by positivity)).2 (by simp)
    simp only [mul_one] at h1 h2
    have e1 : a ≤ b := le_of_mul_le_mul_left h1 hk
    have e2 : b ≤ a := le_of_mul_le_mul_left h2 hk
    linarith
  · rintro rfl Min R _ _
    exact Iff.rfl

/-- **MERGE. The step that merges the observers' own surfaces into one, stated exactly, and what
it requires** (`OWN_BOUNDARY.md`, G2.2, as corrected by `CHECK-OWNB.md`, K2 and K11).

For every index type `ι` of observers (any number of them, at any places, on platforms or in any
motion, each with its clock rate `fO i > 0` in A's units: for an observer in motion `f/γ`,
`moving_observer_reads`) and every setting `S`:

* (M1) the factors cancel: if observer `i` reads the amount inside as `𝓜_in/f_i` (A3.3) and lays
  its own unit over the area radius too (`R/f_i`), its condition is `R ≤ 2G·𝓜_in/C²`, for every
  amount and every area radius `R > 0`. This is conjunct (vi) of
  `own_length_surface_of_every_observer`, called here (K11), not proved again;
* (M2) for every factor `α i > 0` on the amount and `φ i > 0` on the length: two observers have the
  same condition for every amount inside and every area radius exactly when `α i/φ i = α j/φ j`,
  and an observer has the condition `R ≤ 2G·𝓜_in/C²` exactly when `α i = φ i`;
* (M3) with A3.3's amount (`α = 1/f`: DEFINITION) and the bridge's lengths (`φ = 1`: B6,
  DEFINITION): the same condition exactly when the clock rates agree; the condition
  `R ≤ 2G·𝓜_in/C²` exactly when the clock rate is 1. For observers in motion, read with
  `fO i = f/γ`: P12 (UNTRACED);
* (M4) the one `G`: with law (T) on the surface (`ā·R² = G·𝓜_in/f_x`: DERIVED, LAW_DERIVATION D0-S,
  from H-P, HINT, and the law at infinite distance, OBSERVED), the amount brought in by A3.3, the
  length by `φ_i > 0`, and the holding acceleration brought in as `ā·f_x/(f_i·φ_i^j)` (A3.2 for its
  work per unit rest amount; `φ_i^(−j)` for the lengths it carries, a HYPOTHESIS: how an
  acceleration enters an account whose lengths take a factor is not derived), the law observer `i`
  writes holds `G_i` exactly when `G_i = G·φ_i^(2−j)`, for EVERY real exponent `j`; and for every
  `j ≠ 2`, `G·φ_i^(2−j) = G` exactly when `φ_i = 1`. With the acceleration's own length in `i`'s
  unit (`j = 1`), `G_i = G·φ_i`; without the length factor (`j = 0`), `G_i = G·φ_i²`; with the
  product `ā·R²` brought in as one amount (`j = 2`), `G_i = G` for every `φ_i`, and form (a) of the
  merge conflicts only with the bridge's B6 (substitutions of this conjunct);
* (M5) the one fixed number in every member's law, for the region's amount: conserved among the
  members of `D` exactly when every clock rate in `D` is 1 (`conservedAmong_fixed_iff`, first
  conjunct, called with the region's amount as the setting's amount).

Class: every setting, every index set, every positive clock rate and factor, every amount and
every area radius `R > 0` ((M2), (M3) quantify over positive amounts and radii, and their
equivalences hold over all reals as well; (M4) asks a positive amount inside and a positive clock
rate of the surface), every exponent `j`; no body, centre, shape, number of bodies, chosen clock or
region is named. Which of Einstein's objects it tests: object (2), his one fixed number ((M5)); not
his test and not a solution. The merge of the observers' surfaces into one is not one of his
objects: it is the premise of general relativity it touches, one causal boundary shared by every
observer (no printed line of the exhibits calls `R = 2G·𝓜/C²` every observer's boundary: CHECK-OWNB
K1). Gate: G1 the claim of the document "Each Observer Has Its Own
Causal Boundary" (the merge) and its G5 (b) 3; G2 `own_length_surface_of_every_observer` (vi) is
(M1) alone and is called; nothing on file states (M2) to (M4); `conservedAmong_fixed_iff` is (M5)
and is called; G3 GENERAL; G4 pass; G5 answers no objection; G6 shows more than conjunct (vi) (the
iff, the price, every `j`); G7 without it the merge of that document is unproved; G8 N (with (M6)
and (M7), N = 3); G9 its physics proof is `OWN_BOUNDARY.md`, G2 (`Merge.md`, to come). -/
theorem merge_of_own_surfaces {ι : Type*} (S : Setting) (fO : ι → ℝ) (hpos : ∀ i, 0 < fO i) :
    -- (M1)
    (∀ (i : ι) (Min R : ℝ), 0 < R →
      (R / fO i ≤ lengthOf S (Min / fO i) ↔ R ≤ lengthOf S Min)) ∧
    -- (M2)
    (∀ (α φ : ι → ℝ), (∀ i, 0 < α i) → (∀ i, 0 < φ i) → ∀ i j : ι,
      ((∀ Min R : ℝ, 0 < Min → 0 < R →
        (φ i * R ≤ lengthOf S (α i * Min) ↔ φ j * R ≤ lengthOf S (α j * Min))) ↔
        α i / φ i = α j / φ j)) ∧
    (∀ (α φ : ι → ℝ), (∀ i, 0 < α i) → (∀ i, 0 < φ i) → ∀ i : ι,
      ((∀ Min R : ℝ, 0 < Min → 0 < R →
        (φ i * R ≤ lengthOf S (α i * Min) ↔ R ≤ lengthOf S Min)) ↔ α i = φ i)) ∧
    -- (M3)
    (∀ i j : ι, (∀ Min R : ℝ, 0 < Min → 0 < R →
        (R ≤ lengthOf S (Min / fO i) ↔ R ≤ lengthOf S (Min / fO j))) ↔ fO i = fO j) ∧
    (∀ i : ι, (∀ Min R : ℝ, 0 < Min → 0 < R →
        (R ≤ lengthOf S (Min / fO i) ↔ R ≤ lengthOf S Min)) ↔ fO i = 1) ∧
    -- (M4), for every exponent `j`
    (∀ (i : ι) (fx abar R Min φi Gi j : ℝ), 0 < fx → 0 < Min → 0 < φi →
        abar * R ^ 2 = S.G * Min / fx →
        (((abar * fx / (fO i * φi ^ j)) * (φi * R) ^ 2 = Gi * (Min / fO i) ↔
            Gi = S.G * φi ^ (2 - j)) ∧
          (j ≠ 2 → (S.G * φi ^ (2 - j) = S.G ↔ φi = 1)))) ∧
    -- (M5)
    (∀ (Min : ℝ) (hMin : 0 < Min) (D : Set ι),
      Proofs.General.Circumstances.ConservedAmong { S with M := Min, hM := hMin } fO
        (fun _ => Min) D ↔ ∀ i ∈ D, fO i = 1) := by
  have hk := k_pos S
  set k := 2 * S.G / S.c ^ 2 with hkdef
  -- the condition `φ R ≤ lengthOf (α Min)` is `R ≤ k·Min·(α/φ)`
  have hform : ∀ (a p Min R : ℝ), 0 < p →
      (p * R ≤ lengthOf S (a * Min) ↔ R ≤ k * Min * (a / p)) := by
    intro a p Min R hp
    rw [lengthOf_eq, ← hkdef]
    rw [show k * Min * (a / p) = (k * (a * Min)) / p by ring]
    rw [le_div_iff₀ hp, mul_comm R p]
  have hM2 : ∀ (α φ : ι → ℝ), (∀ i, 0 < α i) → (∀ i, 0 < φ i) → ∀ i j : ι,
      ((∀ Min R : ℝ, 0 < Min → 0 < R →
        (φ i * R ≤ lengthOf S (α i * Min) ↔ φ j * R ≤ lengthOf S (α j * Min))) ↔
        α i / φ i = α j / φ j) := by
    intro α φ hα hφ i j
    have e : (∀ Min R : ℝ, 0 < Min → 0 < R →
        (φ i * R ≤ lengthOf S (α i * Min) ↔ φ j * R ≤ lengthOf S (α j * Min))) ↔
        (∀ Min R : ℝ, 0 < Min → 0 < R →
          (R ≤ k * Min * (α i / φ i) ↔ R ≤ k * Min * (α j / φ j))) := by
      constructor
      · intro h Min R hm hr
        rw [← hform _ _ _ _ (hφ i), ← hform _ _ _ _ (hφ j)]
        exact h Min R hm hr
      · intro h Min R hm hr
        rw [hform _ _ _ _ (hφ i), hform _ _ _ _ (hφ j)]
        exact h Min R hm hr
    rw [e]
    exact same_condition_iff k _ _ hk (div_pos (hα i) (hφ i)) (div_pos (hα j) (hφ j))
  have hM2b : ∀ (α φ : ι → ℝ), (∀ i, 0 < α i) → (∀ i, 0 < φ i) → ∀ i : ι,
      ((∀ Min R : ℝ, 0 < Min → 0 < R →
        (φ i * R ≤ lengthOf S (α i * Min) ↔ R ≤ lengthOf S Min)) ↔ α i = φ i) := by
    intro α φ hα hφ i
    have e : (∀ Min R : ℝ, 0 < Min → 0 < R →
        (φ i * R ≤ lengthOf S (α i * Min) ↔ R ≤ lengthOf S Min)) ↔
        (∀ Min R : ℝ, 0 < Min → 0 < R → (R ≤ k * Min * (α i / φ i) ↔ R ≤ k * Min * 1)) := by
      constructor
      · intro h Min R hm hr
        rw [← hform _ _ _ _ (hφ i), mul_one, show k * Min = lengthOf S Min by rw [lengthOf_eq]]
        exact h Min R hm hr
      · intro h Min R hm hr
        rw [hform _ _ _ _ (hφ i), show lengthOf S Min = k * Min * 1 by rw [lengthOf_eq]; ring]
        exact h Min R hm hr
    rw [e, same_condition_iff k _ _ hk (div_pos (hα i) (hφ i)) one_pos,
      div_eq_one_iff_eq (hφ i).ne']
  refine ⟨?_, hM2, hM2b, ?_, ?_, ?_, ?_⟩
  · -- (M1): conjunct (vi) of `own_length_surface_of_every_observer`, called
    intro i Min R hR
    have h := (own_length_surface_of_every_observer (E := ℝ) S (fun _ => fO i) 0 Min R
      hR).2.2.2.2.2.2.2.2 0 (hpos i)
    exact h
  · -- (M3), two observers
    intro i j
    have h := hM2 (fun l => 1 / fO l) (fun _ => 1) (fun l => by have := hpos l; positivity)
      (fun _ => one_pos) i j
    simp only [one_mul, div_one] at h
    rw [show (∀ Min R : ℝ, 0 < Min → 0 < R →
        (R ≤ lengthOf S (Min / fO i) ↔ R ≤ lengthOf S (Min / fO j))) ↔
        (∀ Min R : ℝ, 0 < Min → 0 < R →
        (R ≤ lengthOf S (1 / fO i * Min) ↔ R ≤ lengthOf S (1 / fO j * Min))) by
      simp only [one_div, inv_mul_eq_div]]
    rw [h]
    constructor
    · intro e
      have := hpos i; have := hpos j
      rw [one_div, one_div, inv_inj] at e
      exact e
    · intro e; rw [e]
  · -- (M3), the observer and A's surface
    intro i
    have h := hM2b (fun l => 1 / fO l) (fun _ => 1) (fun l => by have := hpos l; positivity)
      (fun _ => one_pos) i
    simp only [one_mul] at h
    rw [show (∀ Min R : ℝ, 0 < Min → 0 < R →
        (R ≤ lengthOf S (Min / fO i) ↔ R ≤ lengthOf S Min)) ↔
        (∀ Min R : ℝ, 0 < Min → 0 < R →
        (R ≤ lengthOf S (1 / fO i * Min) ↔ R ≤ lengthOf S Min)) by
      simp only [one_div, inv_mul_eq_div]]
    rw [h, one_div, inv_eq_one]
  · -- (M4), for every exponent `j`
    intro i fx abar R Min φi Gi j hfx hMin hφ hlaw
    have hfi := (hpos i).ne'
    have hG := S.hG
    have hφj : 0 < φi ^ j := Real.rpow_pos_of_pos hφ j
    have hsub : φi ^ (2 - j) = φi ^ 2 / φi ^ j := by
      rw [Real.rpow_sub hφ, Real.rpow_two]
    refine ⟨?_, fun hj => ?_⟩
    · have h1 : abar * R ^ 2 * fx = S.G * Min := by rw [hlaw]; field_simp
      have e : (abar * fx / (fO i * φi ^ j)) * (φi * R) ^ 2 =
          (S.G * φi ^ (2 - j)) * (Min / fO i) := by
        rw [hsub]
        field_simp
        linear_combination h1
      rw [e]
      constructor
      · intro h
        have hm : Min / fO i ≠ 0 := div_ne_zero hMin.ne' hfi
        exact (mul_right_cancel₀ hm h).symm
      · intro h; rw [h]
    · have hj' : (2 - j) ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
      constructor
      · intro h
        have h2 : φi ^ (2 - j) = 1 := by
          have := mul_left_cancel₀ hG.ne' (h.trans (mul_one S.G).symm)
          exact this
        rw [Real.rpow_def_of_pos hφ] at h2
        have h3 : Real.log φi * (2 - j) = 0 := by
          have := Real.exp_eq_one_iff (Real.log φi * (2 - j)) |>.mp h2
          exact this
        have h4 : Real.log φi = 0 := (mul_eq_zero.mp h3).resolve_right hj'
        exact Real.eq_one_of_pos_of_log_eq_zero hφ h4
      · intro h; rw [h, Real.one_rpow, mul_one]
  · -- (M5)
    intro Min hMin D
    exact (Proofs.General.Circumstances.conservedAmong_fixed_iff
      { S with M := Min, hM := hMin } fO D).1

/-- A step of (M6): for observers on platforms with positive clock rates, the same condition for
every amount inside and every radius exactly when the clock rates agree. Mathematics. -/
theorem cond_platform_iff (S : Setting) (fa fb : ℝ) (ha : 0 < fa) (hb : 0 < fb) :
    (∀ Min R : ℝ, 0 < Min → 0 < R →
      (R ≤ lengthOf S (Min / fa) ↔ R ≤ lengthOf S (Min / fb))) ↔ fa = fb := by
  have e : ∀ Min y : ℝ, lengthOf S (Min / y) = (2 * S.G / S.c ^ 2) * Min * (1 / y) := by
    intro Min y; unfold lengthOf; ring
  simp only [e]
  rw [same_condition_iff _ _ _ (k_pos S) (by positivity) (by positivity)]
  constructor
  · intro h
    rw [one_div, one_div, inv_inj] at h
    exact h
  · intro h; rw [h]

/-- **MERGE (M6), at places, with the path** (`OWN_BOUNDARY.md`, G2.2 (M6)).

For every real normed space `E` of places, every setting `S`, every clock rate `f` of moments and
places, every moment `T`, every acceleration `g` that holds an observer on a platform and every
path `x` with velocity `x′` from `x a` to `x b` at the moment `T`, with the clock step `∇ₓf = g/C²`
at the places of the path (DERIVED from A3.1 and A3.2: `clockStep_from_conservation`,
`Proofs\General\Clock.lean`), a positive clock rate there and a continuous integrand
(mathematics): the observers on platforms at the two ends have the same condition (one own
surface), for every amount inside and every area radius, exactly when the integral of f · dr along
the path is zero. It calls conjunct (i) with the path of `own_length_surface_of_every_observer`
(CB-L1) and `cond_platform_iff`; ln is one to one on the positive numbers.

With the observer A at infinite distance at one end: by (M3) and
`clock_one_iff_fdr_integral_to_infinity_zero` (`Proofs/FieldEquations/SameClock.lean`), exactly
when the integral of f · dr from the place out to infinite distance is zero (a substitution, no
proof of its own). For observers in any motion, with P12 (UNTRACED): (M3) with `f_O = f/γ`, whose
condition `f_O = f_{O′}` is `I(O, O′) = 0` of `fixed_amount_conserved_iff_fdr_zero`
(`Proofs/General/Circumstances.lean`).

Class: every space of places, every moment, every clock rate, every path with the hypotheses;
no body, centre, number of bodies or region is named. The premise of general relativity it
touches: one causal boundary shared by every observer; the mathematics gives one exactly where the
integral of f · dr between them is zero (its reading as a causal boundary: P11, HINT). Which of
Einstein's objects it tests: none of the three. Gate: G1 the merge of the document "Each Observer Has Its
Own Causal Boundary"; G2 nothing on file states it (it is (M3) with CB-L1); G3 GENERAL; G4 to G6
pass; G7 needed; G8 N; G9 `OWN_BOUNDARY.md`, G2. -/
theorem own_surfaces_one_iff_fdr_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting) (f : ℝ × E → ℝ) (T : ℝ) (g : ℝ × E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b,
      HasFDerivAt (fun y => f (T, y)) ((1 / S.c ^ 2) • g (T, x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (T, x s))
    (hk : ContinuousOn (fun s => g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) (Set.uIcc a b)) :
    (∀ Min R : ℝ, 0 < Min → 0 < R →
      (R ≤ lengthOf S (Min / f (T, x a)) ↔ R ≤ lengthOf S (Min / f (T, x b)))) ↔
      (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) = 0 := by
  have hpa := hpos a Set.left_mem_uIcc
  have hpb := hpos b Set.right_mem_uIcc
  have hW := ((own_length_surface_of_every_observer S f T 1 1 one_pos).2.1
    g x x' a b hx hstep hpos hk).1
  rw [cond_platform_iff S _ _ hpa hpb, ← hW, sub_eq_zero]
  constructor
  · intro h; rw [h]
  · intro h
    exact Real.log_injOn_pos (Set.mem_Ioi.2 hpa) (Set.mem_Ioi.2 hpb) h.symm

/-- **MERGE (M7), the condition at an observer's own place** (`OWN_BOUNDARY.md`, G1, "Added here",
and G2.2 (M7), with `CHECK-OWNB.md`, K4).

For every setting `S`, every clock rate `fO > 0` of an observer at a place whose surface of equal
clock rate has the clock rate `fx > 0`, area radius `R > 0` and amount inside `Min`, with law (T)
there (`ā·R² = G·𝓜_in/f_x`: DERIVED, LAW_DERIVATION D0-S, from H-P, HINT, and the law at infinite
distance, OBSERVED): the observer lies on or inside its own surface, `R ≤ lengthOf(𝓜_in/f_O)`,
exactly when `fO/fx ≤ 2ā·R/C²`; and for an observer in motion, `fO = fx/γ` (`γ > 0`;
`moving_observer_reads`), exactly when `1/γ ≤ 2ā·R/C²`. The moving conjunct reads the area radius
in O's account with no factor: the element of the surface at O's own place lies across O's motion
(the bridge's C7, special relativity at a place, IMPORT, reduced), but the area radius is the area
of the whole surface, most of it at other places, so its entering O's account with no factor is P12
(UNTRACED) (K4).

The premise of general relativity it touches: one causal boundary shared by every observer, the
same whatever the observer's motion. The mathematics gives each observer its own condition at its
own place, a finite value: on a platform (`f_O = f_x`) `1 ≤ 2ā·R/C²`, in motion `1/γ ≤ 2ā·R/C²`, so
that an observer passing a place fast enough (`γ ≥ C²/(2ā·R)` where `ā·R > 0`) lies on or inside its
own surface there; no clock rate reaching zero enters it. Which of Einstein's objects it tests: none
of the three.

Class: every setting, every positive clock rate of the observer and of the surface, every area
radius, amount and holding acceleration with law (T), every `γ > 0`; no body, centre, number of
bodies or region is named. Gate: G1 the condition at the observer's own place (the document's 3.1
(iii), (iv) and G5 (b) 3); G2 conjunct (iii) of `own_length_surface_of_every_observer` at `W = 0`
covers the observer on a platform only; G3 GENERAL; G4 to G6 pass; G7 needed for the observer in
motion; G8 N; G9 `OWN_BOUNDARY.md`, G1. -/
theorem own_surface_at_own_place (S : Setting) (fO fx abar R Min : ℝ) (hfO : 0 < fO)
    (hfx : 0 < fx) (hR : 0 < R) (hlaw : abar * R ^ 2 = S.G * Min / fx) :
    (R ≤ lengthOf S (Min / fO) ↔ fO / fx ≤ 2 * abar * R / S.c ^ 2) ∧
    (∀ γ : ℝ, 0 < γ → fO = fx / γ →
      (R ≤ lengthOf S (Min / fO) ↔ 1 / γ ≤ 2 * abar * R / S.c ^ 2)) := by
  have hc2 : 0 < S.c ^ 2 := by have := S.hc; positivity
  have hMin : S.G * Min = abar * R ^ 2 * fx := by rw [hlaw]; field_simp
  have key : R ≤ lengthOf S (Min / fO) ↔ fO / fx ≤ 2 * abar * R / S.c ^ 2 := by
    unfold lengthOf
    rw [show 2 * S.G * (Min / fO) / S.c ^ 2 = 2 * (S.G * Min) / (fO * S.c ^ 2) by ring]
    rw [hMin, le_div_iff₀ (by positivity), div_le_div_iff₀ hfx hc2,
      show 2 * (abar * R ^ 2 * fx) = R * (2 * abar * R * fx) by ring]
    constructor
    · intro h; exact le_of_mul_le_mul_left h hR
    · intro h; exact mul_le_mul_of_nonneg_left h hR.le
  refine ⟨key, fun γ hγ hfγ => ?_⟩
  rw [key, hfγ]
  have := hfx.ne'
  have := hγ.ne'
  rw [show fx / γ / fx = 1 / γ by field_simp]

end Proofs.General.Merge

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.Merge.lengthOf_eq
#print axioms Proofs.General.Merge.k_pos
#print axioms Proofs.General.Merge.same_condition_iff
#print axioms Proofs.General.Merge.merge_of_own_surfaces
#print axioms Proofs.General.Merge.cond_platform_iff
#print axioms Proofs.General.Merge.own_surfaces_one_iff_fdr_zero
#print axioms Proofs.General.Merge.own_surface_at_own_place
