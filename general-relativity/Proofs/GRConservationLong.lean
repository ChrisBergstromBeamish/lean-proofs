import Mathlib
import Proofs.GRConservation
import Proofs.HiddenStaticConstant.CountPower
import Proofs.EinsteinCorrected

/-!
# GRC-5, GRC-6: general relativity's conservation passes where the count is long

Module `Proofs.GRConservationLong`. Imports Mathlib, `Proofs.GRConservation` (GRC-1, GRC-2),
PROOF-3's `Proofs.HiddenStaticConstant.CountPower` (the laws holding `𝓜/fⁿ`) and
`Proofs.EinsteinCorrected` (EC-0 to EC-4).

GRC-5: it passes where the count is long at every place (the law holding `𝓜/f²`). GRC-6: it
passes for every power `n` of the laws holding `𝓜/fⁿ`. The summary: it passes where the count
is short, where it is exact and where it is long.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026), word for word (HINT): "Can we also say where it breaks, where the
count is long at every place and also define count better?"

## The count, as axiom A3 defines it

"The count" below always means these definitions of the library (PROOF-2 `Basic`) and nothing
else:

* `𝓜` (`Setting.M`, D1): the complete count inside the closed surface, in A's units.
* A frame's law of gravity holds a count `m r` at the place `r`: `g_hold r = G m r / r²` (D6,
  `LawOfGravity`).
* An energy that the frame at `r` reads as `E` counts `f r · E` in A's units, with `f` the clock
  rate (D3, `toA`; statement 1).
* The count in A's units at the place `r` is `toA f r (m r)`: the count in the law of the frame
  at `r`, converted to A's units.
* The count closes (D8, `CountCloses`; axiom A3, item 3) when `toA f r (m r) = 𝓜` at every place
  `r > r₀`. At one place `r` the count is short when `toA f r (m r) < 𝓜`, exact when
  `toA f r (m r) = 𝓜`, long when `𝓜 < toA f r (m r)`.

D8 is a definition (axiom A3). The other premises below do not give it (L2.10,
`countCloses_not_forced`).

## The two sides

* The documents' side: the count above; premise 3's clock step with the ruler `dr/f` (D5,
  `ClockStep`; HINT, the contract's P3); a law holding a count (D6; its inverse square is
  premise 1, the piece `InverseSquare`); the clock at A's rate far away (D7, `FarNormalized`;
  DEFINITION); Newton's law far away (D12, `NewtonFarAway`; OBSERVED); the ruler `B = 1/f` of
  OB-4 (`rulerOf`; DERIVED in FIELD-1 with special relativity at one place, FOLLOWS in SR-1).
* General relativity's (comparison side, IMPORT; stated, never assumed): `GRConserves κ g T s`,
  that is `G_μν = κ T_μν` and `∇_μ T^μν = 0` on `s`; and the source read from the metric by
  Einstein's equations, `grSource κ g = G^μν/κ`. It is a premise of no result here: it is what
  is tested.

## The family

PROOF-3's laws holding the count `𝓜/fⁿ`, `n = 0, 1, 2, …`. Each has one clock, `powClock S n`,
with `f^(n+1) = 1 − (n+1)L/(2r)` on `r > (n+1)L/2` (`power_law_clock`, `powClock_admissible`;
`power_law_clock_unique` below). `n = 0` is the hidden static constant, clock `1 − L/(2r)`
(GRC-2). `n = 1` is the count as each frame reads it, clock `√(1 − L/r)` (EC-3, EC-4); it is the
power that PROOF-3's routes give (`update_power_forces_one`, `own_readings_iff`). `n = 2` has
the clock `(1 − 3L/(2r))^(1/3)`. For `n ≠ 1` the count does not close (`countCloses_power_iff`);
those powers enter here only as the arrangements on which general relativity's conservation is
tested.

## The premise of general relativity this bears on

That `∇_μ T^μν = 0`, for the source `T` that Einstein's equations read from one metric, is the
conservation of energy (comparison side, IMPORT). GRC-5, GRC-6 and the summary show that this
statement holds alike where the count is short, where it is exact and where it is long. On
general relativity's side it is the vacuum equation, with `T = 0` set in empty space, that
separates `n = 1` from the other powers (GRC-6, conjuncts 6 and 7); its conservation does not
(conjunct 3). The count separates them with no premise about the source (conjunct 5).

## Contents

1. `roundData_power_law`, `gr_conservation_power_law`: GRC-1 applied to every positive clock
   that satisfies the clock step with a law holding `𝓜/fⁿ`.
2. `powClock_region_nonneg`, `powClock_pos`, `powClock_pow_succ`, `powClock_lt_one`,
   `power_law_clock_unique`, `powClock_zero`, `powClock_one`, `powClock_two`, `powMetric_one`:
   the clock `powClock S n`.
3. `powClock_count`: the count in A's units, `𝓜 f^(1−n)`: short for `n = 0`, exact for `n = 1`,
   long for `n ≥ 2`.
4. `ricci_zero_of_einstein_zero`, `einstein_zero_of_ricci_zero`, `grSource_zero_of_ricci_zero`,
   `grSource_ne_zero_of_ricci00`, `ricci_zero_of_vacuum`, `region_nonempty`,
   `powMetric_one_ricci_zero`: the source general relativity reads, against `R_μν`.
5. GRC-6 `gr_conservation_passes_for_every_power`.
6. GRC-5 `gr_conservation_passes_where_count_is_long`.
7. The summary `gr_conservation_cannot_tell_short_exact_long`.

## What the module does not show

* It does not show that the clocks of `n ≠ 1` are solutions of Einstein's vacuum equation. They
  are not: for `n ≠ 1`, `R₀₀ ≠ 0` at every place of the region (OB-13, EC-1), and the source
  that general relativity reads from them into empty space, `G^μν/κ`, is not zero at any place
  (both are conjuncts of GRC-6). The statements here are about what general relativity's
  conservation test passes when the source is read from the metric by `G = κT`. They are not
  about its vacuum solutions. With the source set to zero in empty space, `GRConserves κ g 0`
  holds for these clocks exactly when `n = 1` (GRC-6, conjunct 6), the power for which the
  count closes (conjunct 5). EC-1 states the same for the one component `R₀₀`. That agreement
  is the function's (PROOF-2, T5.1 to T5.3); it is no confirmation of general relativity's
  premise that its equations produce this clock and ruler.
* It does not show that `∇_μ T^μν = 0` fails anywhere. GRC-1 proves that it holds.
* It shows nothing for a ruler other than `1/f`, for a power that is not a natural number,
  inside the body, for more than one body, or for bodies that move.
* It reads no observation. The surface redshift separates the powers (PROOF-3,
  `surfaceClock_strictAnti`, `redshift_fixes_power`); general relativity's conservation, with
  the source read from the metric, holds for every one of them.
-/

open Filter Topology

namespace Proofs.GRConservation

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations

/-! ## 1. GRC-1 applied to every clock of a law holding `𝓜/fⁿ` -/

/-- The clock `powClock S n` with the ruler `1/f` of OB-4, as one metric:
`ds² = −c²f²dt² + dr²/f² + r²dΩ²`, `f = powClock S n`. A definition. Comparison side. -/
noncomputable abbrev powMetric (S : Setting) (n : ℕ) : X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  roundMetric S.c (powClock S n) (rulerOf (powClock S n))

/-- For every power `n` and every positive clock `f` on `r > r₀ ≥ 0` that satisfies the clock
step with a law holding `𝓜/fⁿ`: the clock and the ruler `1/f` have a first and a second
derivative there and neither is zero (`RoundData`). The clock's derivatives are OB-13's:
`f′ = G𝓜/(c² fⁿ r²)` (`powF1`) and its derivative (`powF2`). Mathematics. -/
theorem roundData_power_law (S : Setting) (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (fun r => S.M / f r ^ n) g r₀) :
    RoundData f (powF1 S n f) (powF2 S n f) (rulerOf f) (rulerOf' f (powF1 S n f))
      (rulerOf'' f (powF1 S n f) (powF2 S n f)) r₀ := by
  have hc := S.hc.ne'
  have hf : ∀ r, r₀ < r → HasDerivAt f (powF1 S n f r) r := by
    intro r hr
    have h := hstep r hr
    rw [hlaw r hr] at h
    convert h using 1
    unfold powF1
    have := (hpos r hr).ne'
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    field_simp
  have hf' : ∀ r, r₀ < r → HasDerivAt (powF1 S n f) (powF2 S n f r) r := fun r hr =>
    hasDerivAt_powF1 S n f r (lt_of_le_of_lt hr₀ hr).ne' (hf r hr) (hpos r hr).ne'
  exact roundData_ruler f (powF1 S n f) (powF2 S n f) r₀ hr₀ hf hf' hpos

/-- GRC-1 applied to the family. For every power `n`, every `κ ≠ 0` and every positive clock `f`
on `r > r₀ ≥ 0` that satisfies the clock step with a law holding `𝓜/fⁿ`: with the ruler `1/f`,
the source that Einstein's equations read from the metric, `G^μν/κ`, satisfies general
relativity's conservation at every place of the region `r > r₀`. -/
theorem gr_conservation_power_law (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) (n : ℕ) (f g : ℝ → ℝ)
    (r₀ : ℝ) (hr₀ : 0 ≤ r₀) (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (fun r => S.M / f r ^ n) g r₀) :
    GRConserves κ (roundMetric S.c f (rulerOf f)) (grSource κ (roundMetric S.c f (rulerOf f)))
      (region r₀) :=
  (gr_conservation_holds_identically κ S.c hκ S.hc.ne'
    (roundData_power_law S n f g r₀ hr₀ hpos hstep hlaw)).1

/-! ## 2. The clock `powClock S n` on `r > (n+1)L/2` -/

/-- The inner radius of the region of the power `n` is not negative: `0 ≤ (n+1)L/2`. -/
theorem powClock_region_nonneg (S : Setting) (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * S.L / 2 := by
  have := L_pos S
  positivity

/-- The clock `powClock S n` is positive at every place `r > (n+1)L/2` (from
`powClock_admissible`). -/
theorem powClock_pos (S : Setting) (n : ℕ) (r : ℝ) (hr : ((n : ℝ) + 1) * S.L / 2 < r) :
    0 < powClock S n r :=
  (powClock_admissible S n).1 r hr

/-- At every place `r > (n+1)L/2`: `f^(n+1) = 1 − (n+1)L/(2r)` for `f = powClock S n` (from
`power_law_clock` and `powClock_admissible`). -/
theorem powClock_pow_succ (S : Setting) (n : ℕ) (r : ℝ) (hr : ((n : ℝ) + 1) * S.L / 2 < r) :
    powClock S n r ^ (n + 1) = 1 - ((n : ℝ) + 1) * S.L / (2 * r) := by
  obtain ⟨hpos, hstep, hlaw, hfar, _⟩ := powClock_admissible S n
  exact power_law_clock S n _ (powClock_region_nonneg S n) _ _ hpos hstep hlaw hfar r hr

/-- The clock `powClock S n` runs slower than A's at every place `r > (n+1)L/2`: `f < 1`. -/
theorem powClock_lt_one (S : Setting) (n : ℕ) (r : ℝ) (hr : ((n : ℝ) + 1) * S.L / 2 < r) :
    powClock S n r < 1 := by
  have hL := L_pos S
  have hr0 : 0 < r := lt_of_le_of_lt (powClock_region_nonneg S n) hr
  by_contra h
  have h1 : 1 ≤ powClock S n r ^ (n + 1) := one_le_pow₀ (not_lt.mp h)
  rw [powClock_pow_succ S n r hr] at h1
  have : 0 < ((n : ℝ) + 1) * S.L / (2 * r) := by positivity
  linarith

/-- The law holding `𝓜/fⁿ` has one clock. A positive clock `f` on `r > r₀ ≥ 0` that satisfies
the clock step with a law holding `𝓜/fⁿ` and is at A's rate far away is `powClock S n` at every
place `r > r₀`; and every such place has `r > (n+1)L/2`. From `power_law_clock`. -/
theorem power_law_clock_unique (S : Setting) (n : ℕ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀) (f g : ℝ → ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r) (hstep : ClockStep S f g r₀)
    (hlaw : LawOfGravity S (fun r => S.M / f r ^ n) g r₀) (hfar : FarNormalized f) (r : ℝ)
    (hr : r₀ < r) : ((n : ℝ) + 1) * S.L / 2 < r ∧ f r = powClock S n r := by
  have hr0 : 0 < r := lt_of_le_of_lt hr₀ hr
  have hfr := hpos r hr
  have h := power_law_clock S n r₀ hr₀ f g hpos hstep hlaw hfar r hr
  have hlt : ((n : ℝ) + 1) * S.L / 2 < r := by
    have h1 : 0 < f r ^ (n + 1) := pow_pos hfr _
    rw [h] at h1
    have h2 : ((n : ℝ) + 1) * S.L / (2 * r) < 1 := by linarith
    rw [div_lt_one (by positivity)] at h2
    linarith
  refine ⟨hlt, ?_⟩
  have h2 := powClock_pow_succ S n r hlt
  exact (pow_left_inj₀ hfr.le (powClock_pos S n r hlt).le (Nat.succ_ne_zero n)).mp
    (h.trans h2.symm)

/-- The clock of `n = 0` is the static constant's clock, `1 − L/(2r)` (D10). -/
theorem powClock_zero (S : Setting) : powClock S 0 = staticClock S := by
  funext r
  unfold powClock staticClock
  rw [surface_clock_zero]
  ring

/-- The clock of `n = 1` is the f · dr clock, `√(1 − L/r)` (D11). -/
theorem powClock_one (S : Setting) : powClock S 1 = fdrClock S := by
  funext r
  unfold powClock fdrClock
  rw [surface_clock_one]

/-- The clock of `n = 2` is `(1 − 3L/(2r))^(1/3)`. -/
theorem powClock_two (S : Setting) (r : ℝ) :
    powClock S 2 r = (1 - 3 * S.L / (2 * r)) ^ ((1 : ℝ) / 3) := by
  unfold powClock
  rw [surface_clock_two, show 3 * (S.L / r) / 2 = 3 * S.L / (2 * r) by ring]

/-- For `n = 1` the clock and ruler are those of f · dr (`fdrB S r = 1 / fdrClock S r`). -/
theorem powMetric_one (S : Setting) :
    powMetric S 1 = roundMetric S.c (fdrClock S) (fdrB S) := by
  unfold powMetric
  rw [powClock_one]
  rfl

/-! ## 3. The count in A's units for the law holding `𝓜/fⁿ` -/

/-- The count in A's units, as axiom A3 defines it (`toA`, D8), for the law holding `𝓜/fⁿ` with
its clock `f = powClock S n`, at every place `r > (n+1)L/2`:
`toA f r (𝓜/fⁿ) · fⁿ = 𝓜 f`; `toA f r (𝓜/fⁿ) = 𝓜 f^(1−n)` (an integer power);
it is less than `𝓜` for `n = 0`, equal to `𝓜` for `n = 1`, greater than `𝓜` for `n ≥ 2`. -/
theorem powClock_count (S : Setting) (n : ℕ) (r : ℝ) (hr : ((n : ℝ) + 1) * S.L / 2 < r) :
    toA (powClock S n) r (S.M / powClock S n r ^ n) * powClock S n r ^ n =
        S.M * powClock S n r ∧
    toA (powClock S n) r (S.M / powClock S n r ^ n) = S.M * powClock S n r ^ (1 - (n : ℤ)) ∧
    (n = 0 → toA (powClock S n) r (S.M / powClock S n r ^ n) < S.M) ∧
    (n = 1 → toA (powClock S n) r (S.M / powClock S n r ^ n) = S.M) ∧
    (2 ≤ n → S.M < toA (powClock S n) r (S.M / powClock S n r ^ n)) := by
  have hM := S.hM
  have hf := powClock_pos S n r hr
  have hf1 := powClock_lt_one S n r hr
  have hfn : 0 < powClock S n r ^ n := pow_pos hf n
  have hval : toA (powClock S n) r (S.M / powClock S n r ^ n) =
      S.M * powClock S n r / powClock S n r ^ n := by
    unfold toA
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hval]
    field_simp
  · rw [hval, zpow_sub₀ hf.ne', zpow_one, zpow_natCast]
    ring
  · rintro rfl
    rw [hval, pow_zero, div_one]
    nlinarith [mul_pos hM (sub_pos.mpr hf1)]
  · rintro rfl
    rw [hval, pow_one]
    field_simp
  · intro hn
    rw [hval, lt_div_iff₀ hfn]
    exact mul_lt_mul_of_pos_left (pow_lt_self_of_lt_one₀ hf hf1 (by omega)) hM

/-! ## 4. The source general relativity reads, against `R_μν` (comparison side) -/

/-- For a round still clock `N` and ruler `B`, at a place where `c`, `N`, `B`, `r` and `sin θ`
are not zero: if every component of Einstein's tensor is zero there, every component of the
Ricci tensor is zero there. From PROOF-1's definitions (the trace gives `R = 2R`).
Mathematics. -/
theorem ricci_zero_of_einstein_zero (c : ℝ) (N B : ℝ → ℝ) (x : X4) (hc : c ≠ 0)
    (hN : N (x 1) ≠ 0) (hB : B (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (h : ∀ μ ν, einstein (roundMetric c N B) x μ ν = 0) (μ ν : Fin 4) :
    ricci (roundMetric c N B) x μ ν = 0 := by
  have hric : ∀ μ ν, ricci (roundMetric c N B) x μ ν =
      1 / 2 * scalarCurv (roundMetric c N B) x * roundMetric c N B x μ ν := by
    intro μ ν
    have h' := h μ ν
    unfold einstein at h'
    linarith
  have h2 : scalarCurv (roundMetric c N B) x = 2 * scalarCurv (roundMetric c N B) x := by
    conv_lhs => unfold scalarCurv
    rw [metricInv_round c N B x hc hN hB hr hs]
    simp only [hric]
    generalize scalarCurv (roundMetric c N B) x = R
    simp only [roundMetric, Matrix.diagonal_apply, Fin.sum_univ_four]
    simp
    field_simp
    ring
  have hR : scalarCurv (roundMetric c N B) x = 0 := by linarith
  rw [hric, hR]
  ring

/-- If every component of the Ricci tensor is zero at a place, every component of Einstein's
tensor is zero there. From PROOF-1's definitions, for every metric. Mathematics. -/
theorem einstein_zero_of_ricci_zero (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4)
    (h : ∀ μ ν, ricci g x μ ν = 0) (μ ν : Fin 4) : einstein g x μ ν = 0 := by
  simp [einstein, scalarCurv, h]

/-- If every component of the Ricci tensor is zero at a place, the source that Einstein's
equations read from the metric, `G^μν/κ`, is zero there. For every metric. Mathematics. -/
theorem grSource_zero_of_ricci_zero (κ : ℝ) (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4)
    (h : ∀ μ ν, ricci g x μ ν = 0) : grSource κ g x = 0 := by
  ext μ ν
  simp [grSource, einsteinUp, einstein, scalarCurv, h]

/-- For round still clocks and rulers (`RoundData`) and `κ ≠ 0`: at a place of the region where
`R₀₀ ≠ 0`, the source that Einstein's equations read from the metric, `G^μν/κ`, is not zero. -/
theorem grSource_ne_zero_of_ricci00 (κ c : ℝ) (hκ : κ ≠ 0) (hc : c ≠ 0)
    {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ} (hD : RoundData N N' N'' B B' B'' r₀) (x : X4)
    (hx : x ∈ region r₀) (h00 : ricci (roundMetric c N B) x 0 0 ≠ 0) :
    grSource κ (roundMetric c N B) x ≠ 0 := by
  intro hzero
  apply h00
  obtain ⟨h1, hr, hs⟩ := region_facts hD.nonneg hx
  apply ricci_zero_of_einstein_zero c N B x hc (hD.neN _ h1) (hD.neB _ h1) hr hs
  intro μ ν
  have hup : einsteinUp (roundMetric c N B) x μ ν = 0 := by
    have h := congrFun (congrFun hzero μ) ν
    simp only [grSource, Matrix.of_apply, Matrix.zero_apply] at h
    exact (div_eq_zero_iff.mp h).resolve_right hκ
  have hdiv : einsteinUp (roundMetric c N B) x μ ν =
      einstein (roundMetric c N B) x μ ν /
        (roundMetric c N B x μ μ * roundMetric c N B x ν ν) :=
    einsteinUp_still_div c (stillData_of_roundData hD) hc x hx μ ν
  have h1' : roundMetric c N B x μ μ ≠ 0 :=
    stillMetric_diag_ne c (stillData_of_roundData hD) hc x hx μ
  have h2' : roundMetric c N B x ν ν ≠ 0 :=
    stillMetric_diag_ne c (stillData_of_roundData hD) hc x hx ν
  rw [hup] at hdiv
  exact (div_eq_zero_iff.mp hdiv.symm).resolve_right (mul_ne_zero h1' h2')

/-- For round still clocks and rulers (`RoundData`): if general relativity's conservation holds
on the region with the source zero, `GRConserves κ g 0`, every component of the Ricci tensor is
zero at every place of the region. -/
theorem ricci_zero_of_vacuum (κ c : ℝ) (hc : c ≠ 0) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀)
    (h : GRConserves κ (roundMetric c N B) 0 (region r₀)) (x : X4) (hx : x ∈ region r₀)
    (μ ν : Fin 4) : ricci (roundMetric c N B) x μ ν = 0 := by
  obtain ⟨h1, hr, hs⟩ := region_facts hD.nonneg hx
  apply ricci_zero_of_einstein_zero c N B x hc (hD.neN _ h1) (hD.neB _ h1) hr hs
  intro μ ν
  rw [h.1 x hx μ ν, lower_zero, mul_zero]

/-- The region `r > r₀`, `0 < θ < π` has a place in it. -/
theorem region_nonempty (r₀ : ℝ) : ∃ x : X4, x ∈ region r₀ := by
  refine ⟨![0, r₀ + 1, Real.pi / 2, 0], ?_, ?_, ?_⟩
  · simp
  · simp [Real.pi_pos]
  · simp [Real.pi_pos]

/-- For `n = 1`, on `r > L`: every component of the Ricci tensor of the clock and ruler is zero
(OB-10, `fdr_ricci_zero`, through `powMetric_one`). -/
theorem powMetric_one_ricci_zero (S : Setting) (x : X4)
    (hx : x ∈ region ((((1 : ℕ) : ℝ) + 1) * S.L / 2)) (μ ν : Fin 4) :
    ricci (powMetric S 1) x μ ν = 0 := by
  have hreg : (((1 : ℕ) : ℝ) + 1) * S.L / 2 = S.L := by
    push_cast
    ring
  rw [hreg] at hx
  rw [powMetric_one]
  exact fdr_ricci_zero S x hx μ ν

/-! ## 5. GRC-6: general relativity's conservation passes for every power -/

/-- **GRC-6.** For every setting `S`, every `κ ≠ 0` and every power `n = 0, 1, 2, …`, with the
clock `f = powClock S n`, the ruler `1/f` (`powMetric S n`) and the region `r > (n+1)L/2`:

1. `f` satisfies the clock step with the law holding `𝓜/fⁿ`, is at A's rate far away, and its
   law gives Newton's law far away (`powClock_admissible`).
2. It is the only such clock: a positive clock on `r > r₀ ≥ 0` that satisfies the clock step
   with a law holding `𝓜/fⁿ` and is at A's rate far away equals `f` at every place `r > r₀`, and
   every such place has `r > (n+1)L/2`.
3. General relativity's conservation holds at every place of the region, with the source
   `G^μν/κ` that Einstein's equations read from the metric (GRC-1).
4. At every place `r > (n+1)L/2`: `0 < f < 1`; the count in A's units, as axiom A3 defines it,
   satisfies `toA f r (𝓜/fⁿ) · fⁿ = 𝓜 f` and `toA f r (𝓜/fⁿ) = 𝓜 f^(1−n)` (an integer power);
   it is less than `𝓜` for `n = 0`, equal to `𝓜` for `n = 1`, greater than `𝓜` for `n ≥ 2`.
5. The count closes on the region exactly when `n = 1` (`countCloses_power_iff`).
6. With the source zero, general relativity's conservation holds on the region exactly when
   `n = 1`: for `n ≠ 1` its first half, `G_μν = κ·0`, fails; `∇_μ 0 = 0` holds for every `n`.
7. At every place of the region: `R₀₀ = 0` exactly when `n = 1` (OB-13), and the source that
   Einstein's equations read from the metric is zero exactly when `n = 1`. -/
theorem gr_conservation_passes_for_every_power (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) (n : ℕ) :
    (ClockStep S (powClock S n) (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2)
        (((n : ℝ) + 1) * S.L / 2) ∧
      LawOfGravity S (fun r => S.M / powClock S n r ^ n)
        (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2) (((n : ℝ) + 1) * S.L / 2) ∧
      FarNormalized (powClock S n) ∧
      NewtonFarAway S (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2)) ∧
    (∀ (r₀ : ℝ) (f g : ℝ → ℝ), 0 ≤ r₀ → (∀ r, r₀ < r → 0 < f r) → ClockStep S f g r₀ →
      LawOfGravity S (fun r => S.M / f r ^ n) g r₀ → FarNormalized f →
      ∀ r, r₀ < r → ((n : ℝ) + 1) * S.L / 2 < r ∧ f r = powClock S n r) ∧
    GRConserves κ (powMetric S n) (grSource κ (powMetric S n))
      (region (((n : ℝ) + 1) * S.L / 2)) ∧
    (∀ r, ((n : ℝ) + 1) * S.L / 2 < r →
      0 < powClock S n r ∧ powClock S n r < 1 ∧
      toA (powClock S n) r (S.M / powClock S n r ^ n) * powClock S n r ^ n =
        S.M * powClock S n r ∧
      toA (powClock S n) r (S.M / powClock S n r ^ n) =
        S.M * powClock S n r ^ (1 - (n : ℤ)) ∧
      (n = 0 → toA (powClock S n) r (S.M / powClock S n r ^ n) < S.M) ∧
      (n = 1 → toA (powClock S n) r (S.M / powClock S n r ^ n) = S.M) ∧
      (2 ≤ n → S.M < toA (powClock S n) r (S.M / powClock S n r ^ n))) ∧
    (CountCloses S (powClock S n) (fun r => S.M / powClock S n r ^ n)
      (((n : ℝ) + 1) * S.L / 2) ↔ n = 1) ∧
    (GRConserves κ (powMetric S n) 0 (region (((n : ℝ) + 1) * S.L / 2)) ↔ n = 1) ∧
    (∀ x ∈ region (((n : ℝ) + 1) * S.L / 2),
      (ricci (powMetric S n) x 0 0 = 0 ↔ n = 1) ∧
      (grSource κ (powMetric S n) x = 0 ↔ n = 1)) := by
  obtain ⟨hpos, hstep, hlaw, hfar, hnewton⟩ := powClock_admissible S n
  have hr₀ := powClock_region_nonneg S n
  have hD := roundData_power_law S n _ _ _ hr₀ hpos hstep hlaw
  have hric : ∀ x ∈ region (((n : ℝ) + 1) * S.L / 2),
      (ricci (powMetric S n) x 0 0 = 0 ↔ n = 1) := fun x hx =>
    (ricci00_every_power S n _ _ _ hr₀ hpos hstep hlaw x hx).2
  have hvac : GRConserves κ (powMetric S n) 0 (region (((n : ℝ) + 1) * S.L / 2)) ↔ n = 1 := by
    constructor
    · intro h
      obtain ⟨x, hx⟩ := region_nonempty (((n : ℝ) + 1) * S.L / 2)
      exact (hric x hx).mp (ricci_zero_of_vacuum κ S.c S.hc.ne' hD h x hx 0 0)
    · rintro rfl
      exact ⟨fun x hx μ ν => by
          rw [einstein_zero_of_ricci_zero _ x (fun μ ν => powMetric_one_ricci_zero S x hx μ ν),
            lower_zero, mul_zero],
        fun x _ ν => covDiv_zero _ x ν⟩
  have hsrc : ∀ x ∈ region (((n : ℝ) + 1) * S.L / 2),
      (grSource κ (powMetric S n) x = 0 ↔ n = 1) := by
    intro x hx
    constructor
    · intro hzero
      by_contra hn
      exact grSource_ne_zero_of_ricci00 κ S.c hκ S.hc.ne' hD x hx
        (fun h => hn ((hric x hx).mp h)) hzero
    · rintro rfl
      exact grSource_zero_of_ricci_zero κ _ x (fun μ ν => powMetric_one_ricci_zero S x hx μ ν)
  refine ⟨⟨hstep, hlaw, hfar, hnewton⟩,
    fun r₀ f g hr0 hp hst hlw hfr r hr => power_law_clock_unique S n r₀ hr0 f g hp hst hlw hfr r hr,
    gr_conservation_power_law S κ hκ n _ _ _ hr₀ hpos hstep hlaw,
    fun r hr => ⟨hpos r hr, powClock_lt_one S n r hr, powClock_count S n r hr⟩, ?_, hvac,
    fun x hx => ⟨hric x hx, hsrc x hx⟩⟩
  exact countCloses_power_iff S n _ _ hpos
    ⟨_, lt_add_one _, (powClock_lt_one S n _ (lt_add_one _)).ne⟩

/-! ## 6. GRC-5: general relativity's conservation passes where the count is long -/

/-- **GRC-5.** For every setting `S` and every `κ ≠ 0`, with the clock `f = powClock S 2`, the
ruler `1/f` (`powMetric S 2`) and the region `r > 3L/2`:

1. `f r = (1 − 3L/(2r))^(1/3)` at every `r`.
2. `f` is a clock of the law holding `𝓜/f²`: it satisfies the clock step with that law on
   `r > 3L/2`, is at A's rate far away, and its law gives Newton's law far away
   (`powClock_admissible`).
3. It is the only such clock: a positive clock on `r > r₀ ≥ 0` that satisfies the clock step
   with a law holding `𝓜/f²` and is at A's rate far away equals `f` at every place `r > r₀`, and
   every such place has `r > 3L/2` (`power_law_clock`).
4. General relativity's conservation holds at every place of the region, with the source
   `G^μν/κ` that Einstein's equations read from the metric (GRC-1).
5. At every place `r > 3L/2`: `0 < f < 1`; the count in A's units, as axiom A3 defines it, is
   `toA f r (𝓜/f²) = 𝓜/f`; `𝓜 < 𝓜/f`, so the count is long; and the exact amount is
   `toA f r (𝓜/f²) − 𝓜 = 𝓜 ((1 − 3L/(2r))^(−1/3) − 1)`. The form chosen for the amount: the
   real power (`Real.rpow`) of the base `1 − 3L/(2r)` with the exponent `−1/3`; by item 1 it
   is `𝓜 (1/f − 1)`.
6. The count does not close on the region.
7. With the source zero, `GRConserves` fails on the region: its first half, `G_μν = κ·0`, fails.
8. At every place of the region `R₀₀ ≠ 0`, and the source that Einstein's equations read from
   the metric is not zero. -/
theorem gr_conservation_passes_where_count_is_long (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) :
    (∀ r, powClock S 2 r = (1 - 3 * S.L / (2 * r)) ^ ((1 : ℝ) / 3)) ∧
    (ClockStep S (powClock S 2) (fun r => S.G * (S.M / powClock S 2 r ^ 2) / r ^ 2)
        (3 * S.L / 2) ∧
      LawOfGravity S (fun r => S.M / powClock S 2 r ^ 2)
        (fun r => S.G * (S.M / powClock S 2 r ^ 2) / r ^ 2) (3 * S.L / 2) ∧
      FarNormalized (powClock S 2) ∧
      NewtonFarAway S (fun r => S.G * (S.M / powClock S 2 r ^ 2) / r ^ 2)) ∧
    (∀ (r₀ : ℝ) (f g : ℝ → ℝ), 0 ≤ r₀ → (∀ r, r₀ < r → 0 < f r) → ClockStep S f g r₀ →
      LawOfGravity S (fun r => S.M / f r ^ 2) g r₀ → FarNormalized f →
      ∀ r, r₀ < r → 3 * S.L / 2 < r ∧ f r = powClock S 2 r) ∧
    GRConserves κ (powMetric S 2) (grSource κ (powMetric S 2)) (region (3 * S.L / 2)) ∧
    (∀ r, 3 * S.L / 2 < r →
      0 < powClock S 2 r ∧ powClock S 2 r < 1 ∧
      toA (powClock S 2) r (S.M / powClock S 2 r ^ 2) = S.M / powClock S 2 r ∧
      S.M < S.M / powClock S 2 r ∧
      toA (powClock S 2) r (S.M / powClock S 2 r ^ 2) - S.M =
        S.M * ((1 - 3 * S.L / (2 * r)) ^ (-(1 : ℝ) / 3) - 1)) ∧
    ¬ CountCloses S (powClock S 2) (fun r => S.M / powClock S 2 r ^ 2) (3 * S.L / 2) ∧
    ¬ GRConserves κ (powMetric S 2) 0 (region (3 * S.L / 2)) ∧
    (∀ x ∈ region (3 * S.L / 2),
      ricci (powMetric S 2) x 0 0 ≠ 0 ∧ grSource κ (powMetric S 2) x ≠ 0) := by
  have h3 : (((2 : ℕ) : ℝ) + 1) * S.L / 2 = 3 * S.L / 2 := by norm_num
  have hL := L_pos S
  have hM := S.hM
  have hall := gr_conservation_passes_for_every_power S κ hκ 2
  rw [h3] at hall
  obtain ⟨hadm, huniq, hgr, hcount, hclose, hvac, hsrc⟩ := hall
  refine ⟨powClock_two S, hadm, huniq, hgr, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hf, hf1, -, -, -, -, hlong⟩ := hcount r hr
    have hr0 : 0 < r := by linarith
    have hval : toA (powClock S 2) r (S.M / powClock S 2 r ^ 2) = S.M / powClock S 2 r := by
      unfold toA
      field_simp
    have hb : 0 < 1 - 3 * S.L / (2 * r) := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    refine ⟨hf, hf1, hval, ?_, ?_⟩
    · rw [← hval]
      exact hlong le_rfl
    · rw [hval, powClock_two, show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hb.le]
      ring
  · intro h
    exact absurd (hclose.mp h) (by norm_num)
  · intro h
    exact absurd (hvac.mp h) (by norm_num)
  · intro x hx
    exact ⟨fun h => absurd ((hsrc x hx).1.mp h) (by norm_num),
      fun h => absurd ((hsrc x hx).2.mp h) (by norm_num)⟩

/-! ## 7. The summary: short, exact, long -/

/-- **The summary.** For every setting `S` and every `κ ≠ 0`, general relativity's conservation,
with the source `G^μν/κ` that Einstein's equations read from the metric, holds in each of three
arrangements, and the count in A's units, as axiom A3 defines it, is short in the first, exact
in the second and long in the third, at every place of its region:

* short (`n = 0`, GRC-2): the static constant's clock `1 − L/(2r)` (which is `powClock S 0`)
  with the ruler `1/f`, on `r > L/2`; the count in A's units, with the law holding `𝓜`, is
  `𝓜 − 𝓜L/(2r) < 𝓜`.
* exact (`n = 1`, GRC-1 with `fdr_roundData`; T3.14 `function_keeps_count`): the clock
  `√(1 − L/r)` (which is `powClock S 1`) with the ruler `1/f` (`fdrB`), on `r > L`; the count in
  A's units, with the law holding `𝓜/f`, is `𝓜`.
* long (`n = 2`, GRC-5): the clock `powClock S 2`, which is `(1 − 3L/(2r))^(1/3)`, with the
  ruler `1/f`, on `r > 3L/2`; the count in A's units, with the law holding `𝓜/f²`, is
  `𝓜/f > 𝓜`. -/
theorem gr_conservation_cannot_tell_short_exact_long (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) :
    (powClock S 0 = staticClock S ∧
      GRConserves κ (staticMetric S) (grSource κ (staticMetric S)) (region (S.L / 2)) ∧
      ∀ r, S.L / 2 < r →
        toA (staticClock S) r (staticConstant S r) = S.M - S.M * S.L / (2 * r) ∧
        toA (staticClock S) r (staticConstant S r) < S.M) ∧
    (powClock S 1 = fdrClock S ∧
      GRConserves κ (roundMetric S.c (fdrClock S) (fdrB S))
        (grSource κ (roundMetric S.c (fdrClock S) (fdrB S))) (region S.L) ∧
      ∀ r, S.L < r → toA (fdrClock S) r (countRead S (fdrClock S) r) = S.M) ∧
    ((∀ r, powClock S 2 r = (1 - 3 * S.L / (2 * r)) ^ ((1 : ℝ) / 3)) ∧
      GRConserves κ (powMetric S 2) (grSource κ (powMetric S 2)) (region (3 * S.L / 2)) ∧
      ∀ r, 3 * S.L / 2 < r →
        toA (powClock S 2) r (S.M / powClock S 2 r ^ 2) = S.M / powClock S 2 r ∧
        S.M < toA (powClock S 2) r (S.M / powClock S 2 r ^ 2)) := by
  have hL := L_pos S
  have hM := S.hM
  obtain ⟨hs1, -, -, hs4, -⟩ := gr_conservation_passes_where_count_breaks S κ hκ
  obtain ⟨hl1, -, -, hl4, hl5, -⟩ := gr_conservation_passes_where_count_is_long S κ hκ
  refine ⟨⟨powClock_zero S, hs1, fun r hr => ?_⟩, ⟨powClock_one S,
    (gr_conservation_holds_identically κ S.c hκ S.hc.ne' (fdr_roundData S)).1,
    (function_keeps_count S (fdrClock S) (fun r => S.G * countRead S (fdrClock S) r / r ^ 2)
      (fun r hr => fdrClock_pos S r hr) (fun r _ => rfl)).1⟩, hl1, hl4, fun r hr => ?_⟩
  · have hr0 : 0 < r := by linarith
    obtain ⟨he, -⟩ := hs4 r hr0
    refine ⟨he, ?_⟩
    rw [he]
    have : 0 < S.M * S.L / (2 * r) := by positivity
    linarith
  · obtain ⟨-, -, hval, hlt, -⟩ := hl5 r hr
    exact ⟨hval, by rw [hval]; exact hlt⟩

/-! ## Axioms -/

#print axioms roundData_power_law
#print axioms gr_conservation_power_law
#print axioms powClock_region_nonneg
#print axioms powClock_pos
#print axioms powClock_pow_succ
#print axioms powClock_lt_one
#print axioms power_law_clock_unique
#print axioms powClock_zero
#print axioms powClock_one
#print axioms powClock_two
#print axioms powMetric_one
#print axioms powClock_count
#print axioms ricci_zero_of_einstein_zero
#print axioms einstein_zero_of_ricci_zero
#print axioms grSource_zero_of_ricci_zero
#print axioms grSource_ne_zero_of_ricci00
#print axioms ricci_zero_of_vacuum
#print axioms region_nonempty
#print axioms powMetric_one_ricci_zero
#print axioms gr_conservation_passes_for_every_power
#print axioms gr_conservation_passes_where_count_is_long
#print axioms gr_conservation_cannot_tell_short_exact_long

end Proofs.GRConservation
