import Mathlib

/-!
# General/RulersAll: the light time, the turn of a ray and the turn of a bound orbit, for every rulers whose second coefficient is bounded

Module `Proofs.General.RulersAll` (the document "How Far Real Systems Are from the Two
Requirements", folder `doc9`, Document 12, 3.5 (iv′) and 7.1 (pp-rall); 4 December 2026). Imports
Mathlib only. No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The derivation: `GR-Dec 3\doc9\derive\RULERS_ALL.md`, sections 2, 3 and 8 (the Lean obligations L1
to L3), with its independent check `GR-Dec 3\reviews\CHECK-RALL.md` (its section 8; its correction
C-3 adds L2 (iv), the slopes `γ₁ ≤ −1`). The deriver's scratch
`doc9\derive\scripts\rall\RulersAll_scratch.lean` (L3 (i) for `u ≠ a, p`) is widened here to every
`u`.

## The claims

* **`light_time_coefficient_every_rulers`** (L1, R1). The light time's coefficient is exactly
  `1 + γ₁` for every rulers `Y = 1 − γ₁u + o(u)`; its remaining terms have a limit when the second
  coefficient is integrable.
* **`light_turn_representation`** (L2 (i), R1′). The total turn of a ray is exactly
  `δ = 2∫₀^{π/2}[1/(Y(u) − u) − 1] dθ`, `u = u(β sin θ)`; its step
  `light_turn_representation_every_clock` holds for every clock rate.
* **`light_turn_enclosure`** (L2 (ii), R3), **`light_turn_enclosure_variable`** (L2 (iii), R3′),
  **`light_turn_bound_slope_le_minus_one`** (L2 (iv), CHECK-RALL C-3). The turn of each ray,
  enclosed for every rulers whose second coefficient is bounded; the variable's own part; the slopes
  `γ₁ ≤ −1`. `light_turn_inverse_exists` and its two corollaries show that the ray's inverse `U`,
  over which the enclosures are stated, exists.
* **`orbit_turn_divided_difference`** (L3 (i), R2 (i)), **`orbit_turn_rulers_on_orbit`** (L3 (ii),
  R2 (ii)), **`orbit_turn_remainder_bound`** (L3 (iii), R2 (iii)). The orbit's equation in Newton's
  form; only the rulers across the orbit enter its turn; what the second coefficient can add to the
  turn is at most `R_M(K, γ₁, a, p)`. `orbitE_divided_difference_bounds` is a step inside the last.

Each claim has a member (`*_member`) that meets all its hypotheses, so that no statement is empty.
The lemmas named `l1_…`, `l2r_…`, `l2e_…`, `l2v_…`, `l3a_…`, `rmA_…`, `rmB_…` are steps inside the
claims (mathematics).

## The class, and the labels

Mathematics of real functions on an interval, in the variable `u = G𝓜/(C²s)` (`s` the area radius;
`u → 0` at infinite distance). Every slope `γ₁`, every bound `K`, every interval, every second
coefficient `k` of the bound that is measurable (the inequalities ask no continuity, as the
derivation's 2.2 says; one statement asks it where the derivation's R1′ asks none:
`light_turn_representation` asks `Y` continuous on `(0, u₀]`, that is `k` continuous there, for its
derivative step `f′ = −f/Y` at every point, and it is that statement which reads the integrals of
`light_turn_enclosure` and `light_turn_bound_slope_le_minus_one` as the ray's turn; the class of the
paths, `free_path`, asks three continuous derivatives in any case, so nothing of the derivation's
class 2.2 is lost), every ray and every bound orbit.
No number of bodies, chosen clock, power, value or special place: there is no difference between inside and outside L. One time coordinate and three distance coordinates: the
specific case the author allows.

The physics enters only through the readings of the setting (`RULERS_ALL.md` 2.1), which are not
statements of this file: with the one fixed number held in the law of every observer on a platform
(`g·s² = G𝓜`, Einstein's object (2): IMPORT, comparison side, the premise under test) and the clock
step (`C²·d ln f/dℓ = g`, DERIVED from A3.1 and A3.2: `clockStep_from_conservation`,
`Proofs/General/Clock.lean`), `d ln f/du = −1/Y` and `f = e^(−Λ)`, `Λ(u) = ∫₀ᵘ dt/Y`, with `f → 1`
at infinite distance (A's units, DEFINITION); the light time and the turns are integrals of the
paths of a round still arrangement (P-paths, the page's 7.1: DERIVED on `free_path` and `light_path`
with the hint R, `path_constant_of_symmetry` and `free_amount_constant_from_conservation`; a physics
proof with no Lean of its own). The setting is a round still arrangement (SPECIFIC in the
arrangement, flagged to the author: `RULERS_ALL.md` section 12 item 3, CHECK-RALL section 9 item 4);
every statement here is GENERAL in the rulers. Uses of conservation: A3.1 and A3.2 (the clock step),
and in the comparison side's place of A3.3, object (2).

Which of Einstein's objects they test: object (2), his one number fixed at infinite distance held in
every observer's law, read with the clock step and the free paths (through `f = e^(−Λ)` and
`E = 1/f² = e^(2Λ)`); not his test, not a solution of his equations, not his calculation of
18 November 1915. The premise of general relativity they touch, as a premise: one number, fixed at
infinite distance, as the amount of energy in every observer's law. With it, for every rulers of the
class, the light time's coefficient is `1 + γ₁` (L1), each ray's turn is enclosed (L2), and the
orbit's turn is within `R_M` of the family member's with the same slope (L3); the instance
`mercury_cassini_every_bounded_rulers` (`Proofs/Instances/RealSystems.lean`) reads Mercury's turn and
Cassini's light through them.
-/

open Real MeasureTheory Filter Topology Set

namespace Proofs.General.RulersAll

/-- The rulers of the class, as a function of `u = G𝓜/(C²s)`: `Y(u) = 1 − γ₁u + u²k(u)`. -/
def rulersY (g : ℝ) (k : ℝ → ℝ) (u : ℝ) : ℝ := 1 - g * u + u ^ 2 * k u

/-- `Λ(u) = ∫₀ᵘ dt/Y(t)`. -/
noncomputable def lam (Y : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, 1 / Y t

/-- `q₋(t) = ((1 + γ₁) − K t)/(1 − (1 + γ₁)t + K t²)`. -/
noncomputable def qMinus (g K t : ℝ) : ℝ := ((1 + g) - K * t) / (1 - (1 + g) * t + K * t ^ 2)

/-- `q₊(t) = ((1 + γ₁) + K t)/(1 − (1 + γ₁)t − K t²)`. -/
noncomputable def qPlus (g K t : ℝ) : ℝ := ((1 + g) + K * t) / (1 - (1 + g) * t - K * t ^ 2)

/-- `Λ₊(t) = ∫₀ᵗ dx/(1 − γ₁x − K x²)`. -/
noncomputable def lamPlus (g K t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, 1 / (1 - g * x - K * x ^ 2)

/-- `Δ_var(u) = (√(1 − 2u)/(1 − 3u) − 1)/(u√(1 − 2u)) − 2`. -/
noncomputable def deltaVar (u : ℝ) : ℝ :=
  (sqrt (1 - 2 * u) / (1 - 3 * u) - 1) / (u * sqrt (1 - 2 * u)) - 2

/-- The first divided difference `E[x, y]`. -/
noncomputable def dd1 (E : ℝ → ℝ) (x y : ℝ) : ℝ := (E y - E x) / (y - x)

/-- The second divided difference `E[a, p, u] = (E[u, p] − E[a, u])/(p − a)`. -/
noncomputable def dd2 (E : ℝ → ℝ) (a p u : ℝ) : ℝ := (dd1 E u p - dd1 E a u) / (p - a)

/-- `Π(u) = 1 − (a + p)·E[a, p, u]/E[a, p]`. -/
noncomputable def orbitPi (E : ℝ → ℝ) (a p u : ℝ) : ℝ := 1 - (a + p) * dd2 E a p u / dd1 E a p

/-- `u(χ) = (a + p)/2 − ((p − a)/2)·cos χ`. -/
noncomputable def orbitU (a p χ : ℝ) : ℝ := (a + p) / 2 - (p - a) / 2 * cos χ

/-- The turn per revolution: `Θ = 2∫₀^π [1/(Y(u)√Π(u)) − 1] dχ`, `u = u(χ)`. -/
noncomputable def orbitTurn (Y E : ℝ → ℝ) (a p : ℝ) : ℝ :=
  2 * ∫ χ in (0 : ℝ)..π, (1 / (Y (orbitU a p χ) * sqrt (orbitPi E a p (orbitU a p χ))) - 1)

/-- `Ẽ(u) = exp(2∫ₐᵘ dt/Y)`: `1/f²` normalized at `a` when `f = e^(−Λ)`, that is with the one fixed
number held in every observer's law and the clock step (`RULERS_ALL.md` 2.1; object (2): IMPORT,
comparison side, the premise under test). -/
noncomputable def orbitE (Y : ℝ → ℝ) (a u : ℝ) : ℝ := exp (2 * ∫ t in a..u, 1 / Y t)

/-! The quantities of `R_M` (`RULERS_ALL.md`, R2 (iii)), each a definition: `y_m` (`rmYm`), the
least of `1 − γ₁u − Ku²` at the ends of `[a, p]`; `y₀m` (`rmY0m`), of `1 − γ₁u`; `Ẽ₀(p)` (`rmE0p`);
`ℓ = K(p³ − a³)/(3y_m y₀m)` (`rmEll`); `D̄` (`rmDbar`); `E₁ = (Ẽ₀(p) − 1)/(p − a)` (`rmE1`);
`E₂ = (2 + γ₁)Ẽ₀(p)/Y₀(p)²` (`rmE2`); `η` (`rmEta`); `ΔΠ = (a + p)η` (`rmDPi`);
`Π₀,lo = 1 − (a + p)E₂/E₁` (`rmPi0lo`); `Π_lo = Π₀,lo − ΔΠ` (`rmPilo`). -/

noncomputable def rmYm (g K a p : ℝ) : ℝ := min (1 - g * a - K * a ^ 2) (1 - g * p - K * p ^ 2)
noncomputable def rmY0m (g a p : ℝ) : ℝ := min (1 - g * a) (1 - g * p)
noncomputable def rmE0p (g a p : ℝ) : ℝ := orbitE (fun u => 1 - g * u) a p
noncomputable def rmEll (g K a p : ℝ) : ℝ := K * (p ^ 3 - a ^ 3) / (3 * rmYm g K a p * rmY0m g a p)
noncomputable def rmDbar (g K a p : ℝ) : ℝ :=
  2 * rmE0p g a p * exp (2 * rmEll g K a p) * K * p ^ 2 / (rmYm g K a p * rmY0m g a p)
    + 2 * rmE0p g a p * (exp (2 * rmEll g K a p) - 1) / rmY0m g a p
noncomputable def rmE1 (g a p : ℝ) : ℝ := (rmE0p g a p - 1) / (p - a)
noncomputable def rmE2 (g a p : ℝ) : ℝ := (2 + g) * rmE0p g a p / (1 - g * p) ^ 2
noncomputable def rmEta (g K a p : ℝ) : ℝ :=
  2 * rmDbar g K a p / ((p - a) * (rmE1 g a p - rmDbar g K a p))
    + rmE2 g a p * rmDbar g K a p / ((rmE1 g a p - rmDbar g K a p) * rmE1 g a p)
noncomputable def rmDPi (g K a p : ℝ) : ℝ := (a + p) * rmEta g K a p
noncomputable def rmPi0lo (g a p : ℝ) : ℝ := 1 - (a + p) * rmE2 g a p / rmE1 g a p
noncomputable def rmPilo (g K a p : ℝ) : ℝ := rmPi0lo g a p - rmDPi g K a p

/-- `R_M(K, γ₁, a, p)`. -/
noncomputable def remainderRM (g K a p : ℝ) : ℝ :=
  2 * π * (K * p ^ 2 / (rmYm g K a p * rmY0m g a p * sqrt (rmPilo g K a p))
    + rmDPi g K a p / (rmY0m g a p * sqrt (rmPilo g K a p) * sqrt (rmPi0lo g a p)
        * (sqrt (rmPilo g K a p) + sqrt (rmPi0lo g a p))))

/-! ## Part L1 -/

section L1

/-- A step (mathematics): `Y = 1 − γ₁u + u²k(u)` is measurable when `k` is. -/
lemma l1_measurable_rulersY {g : ℝ} {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (rulersY g k) := by
  unfold rulersY
  fun_prop

/-- A step (mathematics): at `u = 0` (infinite distance) the rulers of the class are `1`. -/
lemma l1_rulersY_zero (g : ℝ) (k : ℝ → ℝ) : rulersY g k 0 = 1 := by
  simp [rulersY]

/-- A step (mathematics): with `Y ≥ y > 0` on `(0, u₀]`, the function `1/Y` is interval integrable
on `[0, u]` for every `0 ≤ u ≤ u₀`. -/
lemma l1_inv_intervalIntegrable {g u0 y : ℝ} {k : ℝ → ℝ} (hy : 0 < y) (hk : Measurable k)
    (hY : ∀ u ∈ Ioc 0 u0, y ≤ rulersY g k u) {u : ℝ} (hu : 0 ≤ u) (huu : u ≤ u0) :
    IntervalIntegrable (fun t => 1 / rulersY g k t) volume 0 u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
  have hYm := l1_measurable_rulersY (g := g) hk
  have hm : Measurable (fun t => 1 / rulersY g k t) := by fun_prop
  refine Measure.integrableOn_of_bounded (M := 1 / y) measure_Ioc_lt_top.ne
    hm.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
  have hYt : y ≤ rulersY g k t := hY t ⟨ht.1, ht.2.trans huu⟩
  have hYpos : 0 < rulersY g k t := hy.trans_le hYt
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hYpos)]
  exact one_div_le_one_div_of_le hy hYt

/-- A step (mathematics): `0 ≤ Λ(u) ≤ u/y` for every `0 ≤ u ≤ u₀`. -/
lemma l1_lam_bounds {g u0 y : ℝ} {k : ℝ → ℝ} (hy : 0 < y)
    (hY : ∀ u ∈ Ioc 0 u0, y ≤ rulersY g k u) {u : ℝ} (hu : 0 ≤ u) (huu : u ≤ u0) :
    0 ≤ lam (rulersY g k) u ∧ lam (rulersY g k) u ≤ u / y := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) u, 0 ≤ 1 / rulersY g k t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, l1_rulersY_zero]
      norm_num
    · exact (one_div_pos.mpr (hy.trans_le (hY t ⟨h0, ht.2.trans huu⟩))).le
  have h0 : 0 ≤ lam (rulersY g k) u := intervalIntegral.integral_nonneg hu hpos
  refine ⟨h0, ?_⟩
  have hb : ‖lam (rulersY g k) u‖ ≤ 1 / y * |u - 0| := by
    unfold lam
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hu] at ht
    have hYt : y ≤ rulersY g k t := hY t ⟨ht.1, ht.2.trans huu⟩
    have hYpos : 0 < rulersY g k t := hy.trans_le hYt
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hYpos)]
    exact one_div_le_one_div_of_le hy hYt
  rw [Real.norm_eq_abs, abs_of_nonneg h0, sub_zero, abs_of_nonneg hu] at hb
  calc lam (rulersY g k) u ≤ 1 / y * u := hb
    _ = u / y := by ring

/-- A step (mathematics): for `x ≥ 0`, `0 ≤ eˣ − 1 − x ≤ x²·eˣ` (from `1 − x ≤ e^(−x)`). -/
lemma l1_exp_bound {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ exp x - 1 - x ∧ exp x - 1 - x ≤ x ^ 2 * exp x := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  have hex := exp_pos x
  have h3 : exp (-x) * exp x = 1 := by rw [← Real.exp_add]; simp
  have h4 : (-x + 1) * exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h2 hex.le
    linarith
  have h5 : exp x - 1 ≤ x * exp x := by linarith
  refine ⟨by linarith, ?_⟩
  have h6 : x * (exp x - 1) ≤ x * (x * exp x) := mul_le_mul_of_nonneg_left h5 hx
  nlinarith

/-- A step (mathematics): `Λ(u) − u = ∫₀ᵘ (1/Y − 1)` for `0 ≤ u ≤ u₀`. -/
lemma l1_lam_sub {g u0 y : ℝ} {k : ℝ → ℝ} (hy : 0 < y) (hk : Measurable k)
    (hY : ∀ u ∈ Ioc 0 u0, y ≤ rulersY g k u) {u : ℝ} (hu : 0 ≤ u) (huu : u ≤ u0) :
    lam (rulersY g k) u - u = ∫ t in (0 : ℝ)..u, (1 / rulersY g k t - 1) := by
  have hint := l1_inv_intervalIntegrable hy hk hY hu huu
  unfold lam
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
  simp

/-- A step (mathematics): with `Y ≥ y > 0` at `t > 0`,
`|1/Y(t) − 1| = |γ₁t − t²k(t)|/Y(t)`. -/
lemma l1_inv_sub_one {g y t : ℝ} {k : ℝ → ℝ} (hy : 0 < y) (hYt : y ≤ rulersY g k t) :
    |1 / rulersY g k t - 1| = |g * t - t * (t * k t)| / rulersY g k t := by
  have hYpos : 0 < rulersY g k t := hy.trans_le hYt
  rw [div_sub_one hYpos.ne', abs_div, abs_of_pos hYpos]
  congr 2
  unfold rulersY
  ring

/-- **L1. The light time's coefficient is exactly `1 + γ₁`, for every rulers** (`RULERS_ALL.md`,
R1; Document 12, 3.5 (iv′)).

For every real `γ₁` (`g`), every `u₀ > 0`, every measurable `k` (`hk`) and every `y > 0` with
`Y(u) = 1 − γ₁u + u²k(u) ≥ y` on `(0, u₀]` (`hY`: the rulers of the class 𝒴 of the derivation, as a
function of `u = G𝓜/(C²s)`, bounded below by a positive number, as CHECK-RALL's verdict on R1 asks),
with `Λ(u) = ∫₀ᵘ dt/Y`:
(i) if `u·k(u) → 0` as `u → 0⁺` (`Y = 1 − γ₁u + o(u)`: the rulers tend to 1 at infinite distance,
with the slope `−γ₁` there), then `(e^(Λ(u))/Y(u) − 1)/u → 1 + γ₁`;
(ii) if `k` is integrable on `(0, u₀]` (a bounded `k` is), then
`(e^(Λ(u))/Y(u) − 1 − (1 + γ₁)u)/u²` is integrable on `(0, u₀]`.

Reading (not a conjunct): with `f = e^(−Λ)` (module text), `e^Λ/Y = 1/(f·Y)` is the light time's
rate `C·dT/ds` at large `s`, less the part of the closest approach that converges (R1, steps 1 and
2); by (i) the light time grows as `s + (1 + γ₁)·(G𝓜/C²)·ln s`, its coefficient `(1 + γ₁)·G𝓜/C³`
whatever the rest of `Y`; by (ii), with `ds = −(G𝓜/C²)·du/u²`, the remaining terms have a limit. The
step from these integrands to the light time is P-paths (a physics proof) and the derivation's R1,
steps 2 and 4, mathematics that this statement does not carry (the part `(e^Λ/Y)·(1/√Q − 1)` has a
finite integral to infinite distance; a rate `1 + (1 + γ₁)·G𝓜/(C²s) + o(1/s)` integrates to
`s + (1 + γ₁)·(G𝓜/C²)·ln s + o(ln s)`). Mathematics.

Class (G3): every `γ₁`, `u₀`, `y` and measurable `k`; no number, no special place (there is no difference between inside and outside L). Which of Einstein's objects it tests: object (2), through
`f = e^(−Λ)`. The premise of general relativity it bears on: module text. Gate: G1 Document 12,
3.5 (iv′), the title claim widened to every rulers of the class (`RULERS_ALL.md` section 11); G2 none
on file (no light-time coefficient in the Lean project); G3 GENERAL in the rulers; G4 pass; G5 answers
REV-DOC9's item 3 by the general statement; G6 gives the page's coefficients `1 + γ_P`, 2, 1, 2 (the
family, `Y = f`, `Y = 1`, R4's line) by substitution; G7 needed (without it the page's NU-5 stands);
G8 N; G9 the derivation's section 3. -/
theorem light_time_coefficient_every_rulers (g u0 y : ℝ) (k : ℝ → ℝ) (hu0 : 0 < u0)
    (hy : 0 < y) (hk : Measurable k) (hY : ∀ u ∈ Ioc 0 u0, y ≤ rulersY g k u) :
    (Tendsto (fun u => u * k u) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun u => (exp (lam (rulersY g k) u) / rulersY g k u - 1) / u) (𝓝[>] 0)
        (𝓝 (1 + g))) ∧
    (IntegrableOn k (Ioc 0 u0) →
      IntegrableOn
        (fun u => (exp (lam (rulersY g k) u) / rulersY g k u - 1 - (1 + g) * u) / u ^ 2)
        (Ioc 0 u0)) := by
  have hYm : Measurable (rulersY g k) := l1_measurable_rulersY hk
  constructor
  · -- (i): the coefficient `1 + γ₁` when `u·k(u) → 0`
    intro hlim
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |t * k t| < 1 := by
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    obtain ⟨δ, hδpos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    have hδ0 : 0 < δ := hδpos
    have hd0 : 0 < min δ u0 := lt_min hδ0 hu0
    -- `|Λ(u) − u| ≤ (|γ₁| + 1)u²/y` near infinite distance
    have hC : ∀ u ∈ Ioo 0 (min δ u0), |lam (rulersY g k) u - u| ≤ (|g| + 1) * u / y * u := by
      intro u hu
      have hu0' : u ≤ u0 := hu.2.le.trans (min_le_right _ _)
      rw [l1_lam_sub hy hk hY hu.1.le hu0']
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
        (C := (|g| + 1) * u / y) (f := fun t => 1 / rulersY g k t - 1) ?_
      · simpa [Real.norm_eq_abs, abs_of_pos hu.1] using hb
      intro t ht
      rw [uIoc_of_le hu.1.le] at ht
      have htd : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans_lt (hu.2.trans_le (min_le_left _ _))⟩
      have hkt : |t * k t| < 1 := hδ htd
      have hYt : y ≤ rulersY g k t := hY t ⟨ht.1, ht.2.trans hu0'⟩
      have hYpos : 0 < rulersY g k t := hy.trans_le hYt
      rw [Real.norm_eq_abs, l1_inv_sub_one hy hYt]
      have hnum : |g * t - t * (t * k t)| ≤ (|g| + 1) * u := by
        calc |g * t - t * (t * k t)| ≤ |g * t| + |t * (t * k t)| := abs_sub _ _
          _ = |g| * t + t * |t * k t| := by rw [abs_mul, abs_mul (t), abs_of_pos ht.1]
          _ ≤ (|g| + 1) * u := by
            nlinarith [abs_nonneg g, abs_nonneg (t * k t), ht.1, ht.2]
      exact div_le_div₀ (mul_nonneg (by positivity) hu.1.le) hnum hy hYt
    -- `(e^Λ − 1 − u)/u → 0`
    have hG : Tendsto (fun u => (exp (lam (rulersY g k) u) - 1 - u) / u) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun u : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hlimC : Tendsto (fun u : ℝ => (exp (u0 / y) / y ^ 2 + (|g| + 1) / y) * u) (𝓝[>] 0)
          (𝓝 0) := by
        simpa using hid.const_mul (exp (u0 / y) / y ^ 2 + (|g| + 1) / y)
      apply squeeze_zero_norm' _ hlimC
      filter_upwards [Ioo_mem_nhdsGT hd0] with u hu
      have hu0' : u ≤ u0 := hu.2.le.trans (min_le_right _ _)
      obtain ⟨hL0, hL1⟩ := l1_lam_bounds hy hY hu.1.le hu0'
      have hLd := abs_le.mp (hC u hu)
      obtain ⟨he0, he1⟩ := l1_exp_bound hL0
      have hexp : exp (lam (rulersY g k) u) ≤ exp (u0 / y) :=
        exp_le_exp.mpr (hL1.trans (div_le_div_of_nonneg_right hu0' hy.le))
      have hsq : lam (rulersY g k) u ^ 2 ≤ (u / y) ^ 2 := pow_le_pow_left₀ hL0 hL1 2
      have hprod : lam (rulersY g k) u ^ 2 * exp (lam (rulersY g k) u) ≤ (u / y) ^ 2 * exp (u0 / y) :=
        mul_le_mul hsq hexp (exp_pos _).le (sq_nonneg _)
      have hid2 : (exp (u0 / y) / y ^ 2 + (|g| + 1) / y) * u ^ 2
          = (u / y) ^ 2 * exp (u0 / y) + (|g| + 1) * u / y * u := by ring
      have hextra : 0 ≤ (u / y) ^ 2 * exp (u0 / y) := by positivity
      have habs : |exp (lam (rulersY g k) u) - 1 - u|
          ≤ (exp (u0 / y) / y ^ 2 + (|g| + 1) / y) * u ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]
      nlinarith
    -- `Y(u) → 1` and `1 + γ₁ − u·k(u) → 1 + γ₁`
    have hYlim : Tendsto (fun u => rulersY g k u) (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto (fun u : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hid.const_mul g)).add (hid.mul hlim)
      simp only [mul_zero, sub_zero, add_zero] at h
      refine h.congr (fun u => ?_)
      unfold rulersY
      ring
    have hH : Tendsto (fun u => 1 + g - u * k u) (𝓝[>] 0) (𝓝 (1 + g)) := by
      simpa using (tendsto_const_nhds (x := 1 + g)).sub hlim
    have hlimF := (hG.add hH).div hYlim one_ne_zero
    rw [zero_add, div_one] at hlimF
    have hlimF' : Tendsto (fun u => ((exp (lam (rulersY g k) u) - 1 - u) / u + (1 + g - u * k u))
        / rulersY g k u) (𝓝[>] 0) (𝓝 (1 + g)) := hlimF
    refine hlimF'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hd0] with u hu
    have hu0' : u ≤ u0 := hu.2.le.trans (min_le_right _ _)
    have hYpos : 0 < rulersY g k u := hy.trans_le (hY u ⟨hu.1, hu0'⟩)
    have hY0 : rulersY g k u ≠ 0 := hYpos.ne'
    have hu0 : u ≠ 0 := hu.1.ne'
    have hYu : rulersY g k u = 1 - g * u + u ^ 2 * k u := rfl
    rw [hYu] at hY0 ⊢
    rw [div_eq_div_iff hY0 hu0, add_mul, div_mul_cancel₀ _ hu0,
      sub_mul (exp (lam (rulersY g k) u) / (1 - g * u + u ^ 2 * k u)), div_mul_cancel₀ _ hY0]
    ring
  · -- (ii): the remaining terms over `u²` are integrable when `k` is
    intro hkint
    set Kint := ∫ t in Ioc 0 u0, |k t| with hKint
    have hKint0 : 0 ≤ Kint := setIntegral_nonneg measurableSet_Ioc (fun t _ => abs_nonneg _)
    -- `|Λ(u) − u| ≤ ((|γ₁| + ∫|k|)/y)·u²`
    have hL2 : ∀ u ∈ Ioc 0 u0, |lam (rulersY g k) u - u| ≤ (|g| + Kint) / y * u ^ 2 := by
      intro u hu
      rw [l1_lam_sub hy hk hY hu.1.le hu.2]
      have hkint_u : IntervalIntegrable (fun t => |k t|) volume 0 u := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le]
        exact Integrable.abs (hkint.mono_set (Ioc_subset_Ioc_right hu.2))
      have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => 1 / rulersY g k t - 1)
        (g := fun t => |g| * u / y + u ^ 2 / y * |k t|) hu.1.le ?_
        (intervalIntegrable_const.add (hkint_u.const_mul _))
      · rw [intervalIntegral.integral_add intervalIntegrable_const (hkint_u.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          Real.norm_eq_abs, smul_eq_mul, sub_zero] at hb
        have hmono : ∫ t in (0 : ℝ)..u, |k t| ≤ Kint := by
          rw [intervalIntegral.integral_of_le hu.1.le]
          exact setIntegral_mono_set (Integrable.abs hkint)
            (ae_restrict_of_forall_mem measurableSet_Ioc (fun t _ => abs_nonneg _))
            (Eventually.of_forall (fun t ht => Ioc_subset_Ioc_right hu.2 ht))
        have hm2 : u ^ 2 / y * ∫ t in (0 : ℝ)..u, |k t| ≤ u ^ 2 / y * Kint :=
          mul_le_mul_of_nonneg_left hmono (div_nonneg (sq_nonneg u) hy.le)
        have hid : u * (|g| * u / y) + u ^ 2 / y * Kint = (|g| + Kint) / y * u ^ 2 := by ring
        linarith
      · refine Eventually.of_forall (fun t ht => ?_)
        have hYt : y ≤ rulersY g k t := hY t ⟨ht.1, ht.2.trans hu.2⟩
        rw [Real.norm_eq_abs, l1_inv_sub_one hy hYt]
        have hnum : |g * t - t * (t * k t)| ≤ |g| * u + u ^ 2 * |k t| := by
          calc |g * t - t * (t * k t)| ≤ |g * t| + |t * (t * k t)| := abs_sub _ _
            _ = |g| * t + t * (t * |k t|) := by
              rw [abs_mul, abs_mul (t), abs_mul (t), abs_of_pos ht.1]
            _ ≤ |g| * u + u ^ 2 * |k t| := by
              have h1 : |g| * t ≤ |g| * u := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg g)
              have h2 : t ^ 2 * |k t| ≤ u ^ 2 * |k t| :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 2) (abs_nonneg (k t))
              linarith
        have hnn : 0 ≤ |g| * u + u ^ 2 * |k t| :=
          add_nonneg (mul_nonneg (abs_nonneg _) hu.1.le) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
        calc |g * t - t * (t * k t)| / rulersY g k t ≤ (|g| * u + u ^ 2 * |k t|) / y :=
              div_le_div₀ hnn hnum hy hYt
          _ = |g| * u / y + u ^ 2 / y * |k t| := by ring
    -- measurability of the function
    have hint0 := l1_inv_intervalIntegrable hy hk hY hu0.le le_rfl
    have hIcc : IntegrableOn (fun t => 1 / rulersY g k t) (uIcc 0 u0) := by
      rw [uIcc_of_le hu0.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu0.le).mp hint0
    have hcont : ContinuousOn (lam (rulersY g k)) (uIcc 0 u0) :=
      intervalIntegral.continuousOn_primitive_interval hIcc
    rw [uIcc_of_le hu0.le] at hcont
    have hLm : AEMeasurable (lam (rulersY g k)) (volume.restrict (Ioc 0 u0)) :=
      ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
    have hfm : AEMeasurable
        (fun u => (exp (lam (rulersY g k) u) / rulersY g k u - 1 - (1 + g) * u) / u ^ 2)
        (volume.restrict (Ioc 0 u0)) := by
      have h1 : AEMeasurable (fun u => exp (lam (rulersY g k) u)) (volume.restrict (Ioc 0 u0)) :=
        Real.measurable_exp.comp_aemeasurable hLm
      have h2 : AEMeasurable (rulersY g k) (volume.restrict (Ioc 0 u0)) := hYm.aemeasurable
      fun_prop
    -- the bound `|r(u)/u²| ≤ (A₀ + B₀|k(u)|)/y`
    set A0 := exp (u0 / y) / y ^ 2 + (|g| + Kint) / y + |1 + g| * |g| with hA0
    set B0 := 1 + |1 + g| * u0 with hB0
    have hbound : Integrable (fun u => (A0 + B0 * |k u|) / y) (volume.restrict (Ioc 0 u0)) :=
      ((integrable_const A0).add ((Integrable.abs hkint).const_mul B0)).div_const y
    refine Integrable.mono' hbound hfm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu => ?_)
    obtain ⟨hL0, hL1⟩ := l1_lam_bounds hy hY hu.1.le hu.2
    have hLd := abs_le.mp (hL2 u hu)
    obtain ⟨he0, he1⟩ := l1_exp_bound hL0
    have hexp : exp (lam (rulersY g k) u) ≤ exp (u0 / y) :=
      exp_le_exp.mpr (hL1.trans (div_le_div_of_nonneg_right hu.2 hy.le))
    have hsq : lam (rulersY g k) u ^ 2 ≤ (u / y) ^ 2 := pow_le_pow_left₀ hL0 hL1 2
    have hprod : lam (rulersY g k) u ^ 2 * exp (lam (rulersY g k) u) ≤ (u / y) ^ 2 * exp (u0 / y) :=
      mul_le_mul hsq hexp (exp_pos _).le (sq_nonneg _)
    have hupos := hu.1
    have hu2 : 0 < u ^ 2 := pow_pos hupos 2
    -- `|e^Λ − 1 − u|/u² ≤ e^(u₀/y)/y² + (|γ₁| + ∫|k|)/y`
    have hE : |(exp (lam (rulersY g k) u) - 1 - u) / u ^ 2|
        ≤ exp (u0 / y) / y ^ 2 + (|g| + Kint) / y := by
      rw [abs_div, abs_of_pos hu2, div_le_iff₀ hu2]
      have hid2 : (exp (u0 / y) / y ^ 2 + (|g| + Kint) / y) * u ^ 2
          = (u / y) ^ 2 * exp (u0 / y) + (|g| + Kint) / y * u ^ 2 := by ring
      have hextra : 0 ≤ (u / y) ^ 2 * exp (u0 / y) := by positivity
      rw [abs_le]
      constructor <;> nlinarith
    have hYt : y ≤ rulersY g k u := hY u hu
    have hYpos : 0 < rulersY g k u := hy.trans_le hYt
    -- the exact form `r/u² = (E/u² − k + (1 + γ₁)γ₁ − (1 + γ₁)u·k)/Y`
    have hform : (exp (lam (rulersY g k) u) / rulersY g k u - 1 - (1 + g) * u) / u ^ 2
        = ((exp (lam (rulersY g k) u) - 1 - u) / u ^ 2 - k u + (1 + g) * g - (1 + g) * u * k u)
            / rulersY g k u := by
      have hY0 : rulersY g k u ≠ 0 := hYpos.ne'
      have hu0 : u ≠ 0 := hupos.ne'
      have hYu : rulersY g k u = 1 - g * u + u ^ 2 * k u := rfl
      rw [hYu] at hY0 ⊢
      field_simp
      ring
    rw [Real.norm_eq_abs, hform, abs_div, abs_of_pos hYpos]
    have hX : |(exp (lam (rulersY g k) u) - 1 - u) / u ^ 2 - k u + (1 + g) * g
        - (1 + g) * u * k u| ≤ A0 + B0 * |k u| := by
      have hk1 := abs_le.mp (le_refl |k u|)
      have hE' := abs_le.mp hE
      have hgg : |(1 + g) * g| = |1 + g| * |g| := abs_mul _ _
      have hgg' := abs_le.mp (le_of_eq hgg)
      have hku : |(1 + g) * u * k u| ≤ |1 + g| * u0 * |k u| := by
        rw [abs_mul, abs_mul, abs_of_pos hupos]
        have := abs_nonneg (1 + g)
        have := abs_nonneg (k u)
        have : |1 + g| * u ≤ |1 + g| * u0 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
        nlinarith
      have hku' := abs_le.mp hku
      have hk2 := neg_abs_le (k u)
      have hk3 := le_abs_self (k u)
      have hgg2 := neg_abs_le ((1 + g) * g)
      have hgg3 := le_abs_self ((1 + g) * g)
      rw [abs_le]
      constructor <;> nlinarith
    have hA0nn : 0 ≤ A0 :=
      add_nonneg (add_nonneg (div_nonneg (exp_pos _).le (sq_nonneg _))
        (div_nonneg (add_nonneg (abs_nonneg _) hKint0) hy.le))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hB0nn : 0 ≤ B0 := add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) hu0.le)
    calc |(exp (lam (rulersY g k) u) - 1 - u) / u ^ 2 - k u + (1 + g) * g - (1 + g) * u * k u|
          / rulersY g k u
        ≤ (A0 + B0 * |k u|) / y :=
          div_le_div₀ (add_nonneg hA0nn (mul_nonneg hB0nn (abs_nonneg _))) hX hy hYt

/-- A member of the class of `light_time_coefficient_every_rulers`: `γ₁ = 0`, `k = 0`, `u₀ = 1`,
`y = 1` (the flat rulers `Y = 1`), which meets every hypothesis of both conjuncts. -/
theorem light_time_coefficient_every_rulers_member :
    ∃ g u0 y : ℝ, ∃ k : ℝ → ℝ, 0 < u0 ∧ 0 < y ∧ Measurable k ∧
      (∀ u ∈ Set.Ioc 0 u0, y ≤ rulersY g k u) ∧ Tendsto (fun u => u * k u) (𝓝[>] 0) (𝓝 0) ∧
      IntegrableOn k (Set.Ioc 0 u0) := by
  refine ⟨0, 1, 1, fun _ => 0, one_pos, one_pos, measurable_const, ?_, ?_, integrableOn_zero⟩
  · intro u _
    simp [rulersY]
  · simp

end L1

/-! ## Part L2R -/

section L2R

/-- A step (mathematics): for `0 < β` and `θ ∈ (0, π/2)`, `β sin θ ∈ (0, β)`. -/
lemma l2r_mul_sin_mem {β θ : ℝ} (hβ : 0 < β) (hθ : θ ∈ Ioo 0 (π / 2)) :
    β * sin θ ∈ Ioo 0 β := by
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hs1 : sin θ < 1 := by
    have := strictMonoOn_sin ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩
      ⟨by linarith [pi_pos], le_rfl⟩ hθ.2
    simpa [sin_pi_div_two] using this
  exact ⟨mul_pos hβ hs0, by nlinarith⟩

/-- A step (mathematics): `θ ↦ β sin θ` maps `(0, π/2)` onto `(0, β)` for `0 < β`. -/
lemma l2r_image_mul_sin {β : ℝ} (hβ : 0 < β) :
    (fun θ => β * sin θ) '' Ioo 0 (π / 2) = Ioo 0 β := by
  ext w
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact l2r_mul_sin_mem hβ hθ
  · intro hw
    have hq0 : 0 < w / β := div_pos hw.1 hβ
    have hq1 : w / β < 1 := (div_lt_one hβ).2 hw.2
    refine ⟨arcsin (w / β), ⟨arcsin_pos.2 hq0, arcsin_lt_pi_div_two.2 hq1⟩, ?_⟩
    show β * sin (arcsin (w / β)) = w
    rw [sin_arcsin (by linarith) hq1.le]
    field_simp

/-- A step (mathematics): `θ ↦ β sin θ` is one to one on `(0, π/2)` for `0 < β`. -/
lemma l2r_injOn_mul_sin {β : ℝ} (hβ : 0 < β) :
    InjOn (fun θ => β * sin θ) (Ioo 0 (π / 2)) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, pi_pos], hx.2.le⟩
  have hy' : y ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hy.1, pi_pos], hy.2.le⟩
  have hs : sin x = sin y := mul_left_cancel₀ hβ.ne' hxy
  exact strictMonoOn_sin.injOn hx' hy' hs

/-- A step (mathematics): for every function `F` and `0 < β`,
`∫_{(0,β)} F(w)/√(β² − w²) dw = ∫_{(0,π/2)} F(β sin θ) dθ` (the substitution `w = β sin θ`). -/
lemma l2r_integral_sin_subst {β : ℝ} (hβ : 0 < β) (F : ℝ → ℝ) :
    ∫ w in Ioo 0 β, F w / sqrt (β ^ 2 - w ^ 2) = ∫ θ in Ioo 0 (π / 2), F (β * sin θ) := by
  rw [← l2r_image_mul_sin hβ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => ((hasDerivAt_sin θ).const_mul β).hasDerivWithinAt) (l2r_injOn_mul_sin hβ)
      (fun w => F w / sqrt (β ^ 2 - w ^ 2))]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hbc : 0 < β * cos θ := mul_pos hβ hc
  have hsq : β ^ 2 - (β * sin θ) ^ 2 = (β * cos θ) ^ 2 := by
    linear_combination (-β ^ 2) * sin_sq_add_cos_sq θ
  simp only [smul_eq_mul]
  rw [hsq, sqrt_sq hbc.le, abs_of_pos hbc, mul_div_cancel₀ _ hbc.ne']

/-- A step (mathematics): `c·(a/(Y c)/S) = a/(Y S)` for `c ≠ 0`. -/
lemma l2r_cancel (c a Y S : ℝ) (hc : c ≠ 0) : c * (a / (Y * c) / S) = a / (Y * S) := by
  rw [show c * (a / (Y * c) / S) = c * a / (c * (Y * S)) by ring, mul_div_mul_left _ _ hc]

/-- **L2 (i), its step for every clock rate: the turn of a ray as an integral over `θ`**
(`RULERS_ALL.md`, R1′, steps 1 to 3, written for every clock rate and every rulers).

For every `u₀ > 0`, every rulers `Y` and every clock rate `f > 0` on `(0, u₀]` (`hf`), continuous
there (`hfc`), with a derivative `f′` (`fd`) on `(0, u₀)` (`hfd`) such that `w = u·f` increases
(`hW`: `f + u·f′ > 0`) and `u·f → 0` at infinite distance (`hinf`): `w` maps `(0, u₀)` one to one onto
`(0, β)`, `β = u₀·f(u₀)`, and for every `U` with `U(w) ∈ (0, u₀)` and `U(w)·f(U(w)) = w` on `(0, β)`,
`∫₀^{u₀} f du/(Y·√(β² − u²f²)) = ∫₀^{π/2} f(U)/(Y(U)·(f(U) + U·f′(U))) dθ`, `U = U(β sin θ)`. No
integrability is asked: the two substitutions (`w = u·f(u)`, `w = β·sin θ`) hold for the integrals as
they stand (`integral_image_eq_integral_abs_deriv_smul`). Mathematics.

With the one fixed number (`f′ = −f/Y`) the right side is `∫ dθ/(Y(U) − U)`
(`light_turn_representation`); with the variable (`f = Y = √(1 − 2u)`, `f′ = −f/(1 − 2u)`) it is
`∫ √(1 − 2U)/(1 − 3U) dθ`, the integral of `light_turn_enclosure_variable` (by substitution; not stated
here). Class (G3): every clock rate and every rulers read as functions of `u`; no number, no special
place (there is no difference between inside and outside L). Which of Einstein's objects it tests:
none (an identity). Gate: G1 Document 12, 3.5 (iv′); G2 none on file; G3 GENERAL; G4 pass; G5 pass;
G6 widens R1′ to every clock rate; G7 needed by `light_turn_representation`; G8 a step; G9 the
derivation's R1′. -/
theorem light_turn_representation_every_clock (u0 : ℝ) (Y f fd : ℝ → ℝ) (hu0 : 0 < u0)
    (hf : ∀ u ∈ Ioc 0 u0, 0 < f u) (hfc : ContinuousOn f (Ioc 0 u0))
    (hfd : ∀ u ∈ Ioo 0 u0, HasDerivAt f (fd u) u)
    (hW : ∀ u ∈ Ioo 0 u0, 0 < f u + u * fd u)
    (hinf : Tendsto (fun u => u * f u) (𝓝[>] 0) (𝓝 0)) :
    (∀ w ∈ Ioo 0 (u0 * f u0), ∃! u, u ∈ Ioo 0 u0 ∧ u * f u = w) ∧
    ∀ U : ℝ → ℝ, (∀ w ∈ Ioo 0 (u0 * f u0), U w ∈ Ioo 0 u0 ∧ U w * f (U w) = w) →
      ∫ u in Ioo 0 u0, f u / (Y u * sqrt ((u0 * f u0) ^ 2 - (u * f u) ^ 2)) =
        ∫ θ in Ioo 0 (π / 2),
          f (U (u0 * f u0 * sin θ)) /
            (Y (U (u0 * f u0 * sin θ)) *
              (f (U (u0 * f u0 * sin θ)) + U (u0 * f u0 * sin θ) * fd (U (u0 * f u0 * sin θ)))) := by
  have hWd : ∀ u ∈ Ioo 0 u0, HasDerivAt (fun u => u * f u) (f u + u * fd u) u := by
    intro u hu
    have := (hasDerivAt_id' u).mul (hfd u hu)
    convert this using 1
    ring
  have hWc : ContinuousOn (fun u => u * f u) (Ioc 0 u0) := continuousOn_id.mul hfc
  have hmono : StrictMonoOn (fun u => u * f u) (Ioc 0 u0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 u0) hWc
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hWd x hx).deriv]
    exact hW x hx
  have hu0mem : u0 ∈ Ioc 0 u0 := ⟨hu0, le_rfl⟩
  have hβpos : 0 < u0 * f u0 := mul_pos hu0 (hf u0 hu0mem)
  have hinj : InjOn (fun u => u * f u) (Ioo 0 u0) := hmono.injOn.mono Ioo_subset_Ioc_self
  have himage : (fun u => u * f u) '' Ioo 0 u0 = Ioo 0 (u0 * f u0) := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mul_pos hu.1 (hf u ⟨hu.1, hu.2.le⟩), hmono ⟨hu.1, hu.2.le⟩ hu0mem hu.2⟩
    · intro hw
      have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u * f u < w := hinf (Iio_mem_nhds hw.1)
      have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u * f u < w ∧ u ∈ Ioo 0 u0 :=
        h1.and (Ioo_mem_nhdsGT hu0)
      obtain ⟨ε, hεw, hε⟩ := hev.exists
      have hcont : ContinuousOn (fun u => u * f u) (Icc ε u0) :=
        hWc.mono (fun x hx => ⟨lt_of_lt_of_le hε.1 hx.1, hx.2⟩)
      obtain ⟨u, hu, hux⟩ := intermediate_value_Ioo hε.2.le hcont ⟨hεw, hw.2⟩
      exact ⟨u, ⟨lt_trans hε.1 hu.1, hu.2⟩, hux⟩
  refine ⟨fun w hw => ?_, fun U hU => ?_⟩
  · rw [← himage] at hw
    obtain ⟨u, hu, hux⟩ := hw
    exact ⟨u, ⟨hu, hux⟩, fun v hv => hinj hv.1 hu (hv.2.trans hux.symm)⟩
  · have hUW : ∀ u ∈ Ioo 0 u0, U (u * f u) = u := by
      intro u hu
      have hwmem : u * f u ∈ Ioo 0 (u0 * f u0) := by rw [← himage]; exact ⟨u, hu, rfl⟩
      obtain ⟨h1, h2⟩ := hU _ hwmem
      exact hinj h1 hu h2
    have step1 : ∫ u in Ioo 0 u0, f u / (Y u * sqrt ((u0 * f u0) ^ 2 - (u * f u) ^ 2)) =
        ∫ w in Ioo 0 (u0 * f u0),
          (f (U w) / (Y (U w) * (f (U w) + U w * fd (U w)))) / sqrt ((u0 * f u0) ^ 2 - w ^ 2) := by
      rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u hu => (hWd u hu).hasDerivWithinAt) hinj
        (fun w => (f (U w) / (Y (U w) * (f (U w) + U w * fd (U w)))) /
          sqrt ((u0 * f u0) ^ 2 - w ^ 2))]
      refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
      simp only [smul_eq_mul]
      rw [hUW u hu, abs_of_pos (hW u hu)]
      exact (l2r_cancel _ _ _ _ (hW u hu).ne').symm
    rw [step1, l2r_integral_sin_subst hβpos
      (fun w => f (U w) / (Y (U w) * (f (U w) + U w * fd (U w))))]

/-- **L2 (i). The turn of a ray, exactly, with the one fixed number** (`RULERS_ALL.md`, R1′;
Document 12, 3.5 (iv′)).

For every `u₀ > 0` and every rulers `Y` continuous on `(0, u₀]` (`hYc`) with `Y > u` there (`hYu`:
the ray exists, as CHECK-RALL's verdict on R1′ asks) and `1/Y` integrable on `(0, u₀)` (`hint`),
with `f = e^(−Λ)`, `Λ(u) = ∫₀ᵘ dt/Y` (the clock rate with the one fixed number and the clock step,
`f → 1` at infinite distance: module text): `w = u·f` maps `(0, u₀)` one to one onto `(0, β)`,
`β = u₀·f(u₀)` (the ray's `G𝓜/(C²b)`, `b = C·J/E`), and for its inverse `U`,
`∫₀^{u₀} f du/(Y·√(β² − u²f²)) = ∫₀^{π/2} dθ/(Y(U) − U)`, `U = U(β sin θ)`. The left side is the half
sweep of the ray from its closest approach `u₀` to infinite distance (P-paths:
`dψ/ds = b·f/(s²·Y·√Q)`, a physics proof), so the ray's total turn is
`δ = 2∫₀^{π/2}[1/(Y(U) − U) − 1] dθ` wherever `1/(Y(U) − U)` is integrable on `(0, π/2)` (under the
hypotheses of `light_turn_enclosure` and of `light_turn_bound_slope_le_minus_one` it is bounded there,
as their proofs show). `Y` continuous is asked only for the derivative
`f′ = −f/Y` at every point (`light_turn_representation_every_clock` is applied). Mathematics.

Class (G3): every rulers with `Y > u`, every ray; no number, no special place (there is no difference between inside and outside L). Which of Einstein's objects it tests: object (2), through
`f = e^(−Λ)`. The premise of general relativity it bears on: module text. Gate: G1 Document 12,
3.5 (iv′); G2 none on file; G3 GENERAL in the rulers; G4 pass; G5 pass; G6 gives the page's turns of
the family, `Y = f`, `Y = 1` and R4's line by substitution; G7 needed (the enclosures are stated on its
right side); G8 N; G9 the derivation's R1′. -/
theorem light_turn_representation (u0 : ℝ) (Y : ℝ → ℝ) (hu0 : 0 < u0)
    (hYc : ContinuousOn Y (Ioc 0 u0)) (hYu : ∀ u ∈ Ioc 0 u0, u < Y u)
    (hint : IntervalIntegrable (fun t => 1 / Y t) volume 0 u0) :
    let f := fun u => exp (-lam Y u)
    (∀ w ∈ Ioo 0 (u0 * f u0), ∃! u, u ∈ Ioo 0 u0 ∧ u * f u = w) ∧
    ∀ U : ℝ → ℝ, (∀ w ∈ Ioo 0 (u0 * f u0), U w ∈ Ioo 0 u0 ∧ U w * f (U w) = w) →
      ∫ u in Ioo 0 u0, f u / (Y u * sqrt ((u0 * f u0) ^ 2 - (u * f u) ^ 2)) =
        ∫ θ in Ioo 0 (π / 2), 1 / (Y (U (u0 * f u0 * sin θ)) - U (u0 * f u0 * sin θ)) := by
  intro f
  have hYpos : ∀ u ∈ Ioc 0 u0, 0 < Y u := fun u hu => lt_trans hu.1 (hYu u hu)
  have hlamc : ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, 1 / Y t) (Icc 0 u0) := by
    have := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hu0.le] at this
  have hfc : ContinuousOn f (Ioc 0 u0) :=
    continuous_exp.comp_continuousOn (hlamc.mono Ioc_subset_Icc_self).neg
  have hlamd : ∀ u ∈ Ioo 0 u0, HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, 1 / Y t) (1 / Y u) u := by
    intro u hu
    have hopen : IsOpen (Ioo (0 : ℝ) u0) := isOpen_Ioo
    have hc : ContinuousOn (fun t => 1 / Y t) (Ioo 0 u0) := by
      apply ContinuousOn.div continuousOn_const (hYc.mono Ioo_subset_Ioc_self)
      intro t ht
      exact (hYpos t ⟨ht.1, ht.2.le⟩).ne'
    have hint' : IntervalIntegrable (fun t => 1 / Y t) volume 0 u := by
      apply hint.mono_set
      rw [uIcc_of_le hu.1.le, uIcc_of_le hu0.le]
      exact Icc_subset_Icc le_rfl hu.2.le
    exact intervalIntegral.integral_hasDerivAt_right hint'
      (hc.stronglyMeasurableAtFilter hopen u hu) (hc.continuousAt (hopen.mem_nhds hu))
  have hfd : ∀ u ∈ Ioo 0 u0, HasDerivAt f (-(f u / Y u)) u := by
    intro u hu
    have hneg : HasDerivAt (fun x => -lam Y x) (-(1 / Y u)) u := (hlamd u hu).neg
    have := hneg.exp
    convert this using 1
    simp only [f]
    ring
  have hWpos : ∀ u ∈ Ioo 0 u0, 0 < f u + u * -(f u / Y u) := by
    intro u hu
    have hY := hYpos u ⟨hu.1, hu.2.le⟩
    have hYu' := hYu u ⟨hu.1, hu.2.le⟩
    have hfpos : 0 < f u := exp_pos _
    have e : f u + u * -(f u / Y u) = f u * (Y u - u) / Y u := by
      field_simp
      ring
    rw [e]
    exact div_pos (mul_pos hfpos (by linarith)) hY
  have hlam_nonneg : ∀ u ∈ Ioc 0 u0, 0 ≤ lam Y u := by
    intro u hu
    unfold lam
    rw [intervalIntegral.integral_of_le hu.1.le]
    exact setIntegral_nonneg measurableSet_Ioc (fun t ht =>
      (one_div_pos.2 (hYpos t ⟨ht.1, ht.2.trans hu.2⟩)).le)
  have hf_le : ∀ u ∈ Ioc 0 u0, f u ≤ 1 := by
    intro u hu
    show exp (-lam Y u) ≤ 1
    rw [exp_le_one_iff]
    linarith [hlam_nonneg u hu]
  have hinf : Tendsto (fun u => u * f u) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT hu0] with u hu
      exact (mul_pos hu.1 (exp_pos _)).le
    · filter_upwards [Ioo_mem_nhdsGT hu0] with u hu
      have := hf_le u ⟨hu.1, hu.2.le⟩
      show u * f u ≤ u
      nlinarith [hu.1]
  obtain ⟨hex, hint_eq⟩ := light_turn_representation_every_clock u0 Y f (fun u => -(f u / Y u))
    hu0 (fun u _ => exp_pos _) hfc hfd hWpos hinf
  refine ⟨hex, fun U hU => ?_⟩
  rw [hint_eq U hU]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hβ : 0 < u0 * f u0 := mul_pos hu0 (exp_pos _)
  have hmem := (hU _ (l2r_mul_sin_mem hβ hθ)).1
  have hYv := hYpos _ ⟨hmem.1, hmem.2.le⟩
  have hYuv := hYu _ ⟨hmem.1, hmem.2.le⟩
  have hfv : 0 < f (U (u0 * f u0 * sin θ)) := exp_pos _
  have hne : Y (U (u0 * f u0 * sin θ)) - U (u0 * f u0 * sin θ) ≠ 0 := by
    have := sub_pos.2 hYuv
    exact this.ne'
  have e : Y (U (u0 * f u0 * sin θ)) *
      (f (U (u0 * f u0 * sin θ)) + U (u0 * f u0 * sin θ) *
        -(f (U (u0 * f u0 * sin θ)) / Y (U (u0 * f u0 * sin θ)))) =
      f (U (u0 * f u0 * sin θ)) * (Y (U (u0 * f u0 * sin θ)) - U (u0 * f u0 * sin θ)) := by
    field_simp
    ring
  rw [e, div_mul_cancel_left₀ hfv.ne', one_div]

/-- Member (mathematics): `u₀ = 1/2`, `Y ≡ 1`, `f(u) = e^(−u)`, `f′(u) = −e^(−u)` meet every
hypothesis of `light_turn_representation_every_clock`. -/
theorem light_turn_representation_every_clock_member :
    ∃ (u0 : ℝ) (Y f fd : ℝ → ℝ), 0 < u0 ∧ (∀ u ∈ Ioc 0 u0, 0 < f u) ∧
      ContinuousOn f (Ioc 0 u0) ∧ (∀ u ∈ Ioo 0 u0, HasDerivAt f (fd u) u) ∧
      (∀ u ∈ Ioo 0 u0, 0 < f u + u * fd u) ∧ Tendsto (fun u => u * f u) (𝓝[>] 0) (𝓝 0) ∧
      Y = fun _ => 1 := by
  refine ⟨1 / 2, fun _ => 1, fun u => exp (-u), fun u => -exp (-u), by norm_num,
    fun u _ => exp_pos _, (continuous_exp.comp continuous_neg).continuousOn,
    fun u _ => ?_, fun u hu => ?_, ?_, rfl⟩
  · have := (hasDerivAt_neg u).exp
    convert this using 1
    simp
  · show 0 < exp (-u) + u * -exp (-u)
    have h2 : 0 < exp (-u) * (1 - u) := mul_pos (exp_pos _) (by linarith [hu.2])
    nlinarith [h2]
  · have hc : Continuous (fun u : ℝ => u * exp (-u)) := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

/-- Member (mathematics): `u₀ = 1/2`, `Y ≡ 1` meet every hypothesis of
`light_turn_representation`. -/
theorem light_turn_representation_member :
    ∃ (u0 : ℝ) (Y : ℝ → ℝ), 0 < u0 ∧ ContinuousOn Y (Ioc 0 u0) ∧ (∀ u ∈ Ioc 0 u0, u < Y u) ∧
      IntervalIntegrable (fun t => 1 / Y t) volume 0 u0 := by
  refine ⟨1 / 2, fun _ => 1, by norm_num, continuousOn_const, fun u hu => ?_, ?_⟩
  · show u < 1
    linarith [hu.2]
  · simp

end L2R

/-! ## Part L2E -/

section L2E

open intervalIntegral

/-- A step (mathematics): `Y(0) = 1`. -/
lemma l2e_rulersY_zero (g : ℝ) (k : ℝ → ℝ) : rulersY g k 0 = 1 := by
  simp [rulersY]

/-- A step (mathematics): `Y` is measurable when `k` is. -/
lemma l2e_measurable_rulersY (g : ℝ) {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (rulersY g k) := by
  unfold rulersY
  fun_prop

/-- A step (mathematics): with `|k| ≤ K` and `Y > u` on `(0, us]`, `Y` is bounded below there by a
positive number. -/
lemma l2e_Y_lower (g K us : ℝ) (k : ℝ → ℝ) (hkK : ∀ u ∈ Ioc 0 us, |k u| ≤ K)
    (hYu : ∀ u ∈ Ioc 0 us, u < rulersY g k u) :
    ∃ y > 0, ∀ u ∈ Ioc 0 us, y ≤ rulersY g k u := by
  have hA : 0 ≤ |g| + |K| := by positivity
  refine ⟨1 / (2 * (|g| + |K| + 1)), by positivity, fun u hu => ?_⟩
  have hδ : 0 < 1 / (2 * (|g| + |K| + 1)) := by positivity
  have hδ2 : 1 / (2 * (|g| + |K| + 1)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hAδ : (|g| + |K|) * (1 / (2 * (|g| + |K| + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  by_cases h : u ≤ 1 / (2 * (|g| + |K| + 1))
  · have hu0 : 0 < u := hu.1
    have hk := hkK u hu
    have hku : -|K| ≤ k u := by
      have := (abs_le.mp (hk.trans (le_abs_self K))).1
      linarith
    have hgu : g * u ≤ |g| * u := mul_le_mul_of_nonneg_right (le_abs_self g) hu0.le
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have hk2 : u ^ 2 * (-|K|) ≤ u ^ 2 * k u := mul_le_mul_of_nonneg_left hku (sq_nonneg u)
    have hK2 : |K| * u ^ 2 ≤ |K| * u := mul_le_mul_of_nonneg_left hu2 (abs_nonneg K)
    have hgδ : |g| * u ≤ |g| * (1 / (2 * (|g| + |K| + 1))) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg g)
    have hKδ : |K| * u ≤ |K| * (1 / (2 * (|g| + |K| + 1))) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg K)
    unfold rulersY
    nlinarith
  · push Not at h
    exact (h.trans (hYu u hu)).le

/-- A step (mathematics): `1/Y` is integrable on every `[a, b] ⊆ [0, us]` where `Y ≥ y > 0`. -/
lemma l2e_intervalIntegrable (g us y : ℝ) (k : ℝ → ℝ) (hk : Measurable k) (hy : 0 < y)
    (hY : ∀ u ∈ Ioc 0 us, y ≤ rulersY g k u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ us) :
    IntervalIntegrable (fun t => 1 / rulersY g k t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (1 / y) ?_
  · exact (measurable_const.div (l2e_measurable_rulersY g hk)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
    have ht' : t ∈ Ioc 0 us := ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hb⟩
    have hYt := hY t ht'
    have hYpos : 0 < rulersY g k t := lt_of_lt_of_le hy hYt
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hYpos)]
    exact one_div_le_one_div_of_le hy hYt

/-- A step (mathematics): `Λ ≥ 0` on `[0, us]` where `Y > 0`. -/
lemma l2e_lam_nonneg (g us y : ℝ) (k : ℝ → ℝ) (hy : 0 < y)
    (hY : ∀ u ∈ Ioc 0 us, y ≤ rulersY g k u) {u : ℝ} (hu : u ∈ Icc 0 us) :
    0 ≤ lam (rulersY g k) u := by
  unfold lam
  apply intervalIntegral.integral_nonneg hu.1
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    simp [l2e_rulersY_zero]
  · exact (one_div_pos.mpr (lt_of_lt_of_le hy (hY t ⟨h, ht.2.trans hu.2⟩))).le

/-- A step (mathematics): `W(u) = u·e^(−Λ(u))` is monotone on `(0, us]` where `Y > u`: for
`u ≤ v`, `Λ(v) − Λ(u) = ∫ᵤᵛ 1/Y ≤ ∫ᵤᵛ 1/t = ln(v/u)`. -/
lemma l2e_W_mono (g us y : ℝ) (k : ℝ → ℝ) (hk : Measurable k) (hy : 0 < y)
    (hY : ∀ u ∈ Ioc 0 us, y ≤ rulersY g k u) (hYu : ∀ u ∈ Ioc 0 us, u < rulersY g k u) :
    MonotoneOn (fun u => u * exp (-lam (rulersY g k) u)) (Ioc 0 us) := by
  intro u hu v hv huv
  have hu0 : 0 < u := hu.1
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hint_v := l2e_intervalIntegrable g us y k hk hy hY le_rfl hv0.le hv.2
  have hint_u := l2e_intervalIntegrable g us y k hk hy hY le_rfl hu0.le hu.2
  have hint_uv := l2e_intervalIntegrable g us y k hk hy hY hu0.le huv hv.2
  have hdiff : lam (rulersY g k) v - lam (rulersY g k) u = ∫ t in u..v, 1 / rulersY g k t :=
    integral_interval_sub_left hint_v hint_u
  have hcont : ContinuousOn (fun t : ℝ => 1 / t) (uIcc u v) := by
    apply continuousOn_const.div continuousOn_id
    intro t ht
    rw [uIcc_of_le huv] at ht
    exact (lt_of_lt_of_le hu0 ht.1).ne'
  have hle : ∫ t in u..v, 1 / rulersY g k t ≤ ∫ t in u..v, 1 / t := by
    apply intervalIntegral.integral_mono_on huv hint_uv hcont.intervalIntegrable
    intro t ht
    have ht' : t ∈ Ioc 0 us := ⟨lt_of_lt_of_le hu0 ht.1, ht.2.trans hv.2⟩
    exact one_div_le_one_div_of_le (lt_of_lt_of_le hu0 ht.1) (hYu t ht').le
  rw [integral_one_div_of_pos hu0 hv0] at hle
  have hsplit : exp (-lam (rulersY g k) v) =
      exp (-lam (rulersY g k) u) * exp (-(lam (rulersY g k) v - lam (rulersY g k) u)) := by
    rw [← exp_add]
    ring_nf
  have h2 : u / v ≤ exp (-(lam (rulersY g k) v - lam (rulersY g k) u)) := by
    rw [hdiff]
    calc u / v = exp (-log (v / u)) := by
          rw [exp_neg, exp_log (div_pos hv0 hu0), inv_div]
      _ ≤ exp (-(∫ t in u..v, 1 / rulersY g k t)) := exp_le_exp.mpr (by linarith)
  show u * exp (-lam (rulersY g k) u) ≤ v * exp (-lam (rulersY g k) v)
  rw [hsplit]
  have hE : 0 < exp (-lam (rulersY g k) u) := exp_pos _
  calc u * exp (-lam (rulersY g k) u) = v * (u / v) * exp (-lam (rulersY g k) u) := by
        field_simp
    _ ≤ v * exp (-(lam (rulersY g k) v - lam (rulersY g k) u)) * exp (-lam (rulersY g k) u) := by
        gcongr
    _ = v * (exp (-lam (rulersY g k) u) *
          exp (-(lam (rulersY g k) v - lam (rulersY g k) u))) := by ring

/-- A step (mathematics): from `u·e^(−L) = w`, `u = w·e^L`. -/
lemma l2e_inv_eq (u w L : ℝ) (h : u * exp (-L) = w) : u = w * exp L := by
  rw [← h, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- A step (mathematics): from `u·e^(−L) = w` with `u ≥ 0`, `L ≥ 0`: `w ≤ u`. -/
lemma l2e_w_le (u w L : ℝ) (hu : 0 ≤ u) (hL : 0 ≤ L) (h : u * exp (-L) = w) : w ≤ u := by
  rw [← h]
  calc u * exp (-L) ≤ u * 1 := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith)) hu
    _ = u := mul_one u

/-- A step (mathematics): a right inverse of a monotone map is monotone. -/
lemma l2e_U_mono (W : ℝ → ℝ) (s T : Set ℝ) (hW : MonotoneOn W s) (U : ℝ → ℝ)
    (hU : ∀ w ∈ T, U w ∈ s ∧ W (U w) = w) : MonotoneOn U T := by
  intro w1 h1 w2 h2 h12
  by_contra hlt
  push Not at hlt
  have hle := hW (hU w2 h2).1 (hU w1 h1).1 hlt.le
  rw [(hU w2 h2).2, (hU w1 h1).2] at hle
  have heq : w1 = w2 := le_antisymm h12 hle
  subst heq
  exact lt_irrefl _ hlt

/-- A step (mathematics): for `0 < θ < π/2` and `β > 0`, `β sin θ ∈ (0, β)`. -/
lemma l2e_sin_mem (β θ : ℝ) (hβ : 0 < β) (hθ : θ ∈ Ioo 0 (π / 2)) : β * sin θ ∈ Ioo 0 β := by
  have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hs1 : sin θ < 1 := by
    have := strictMonoOn_sin ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩
      ⟨by linarith [pi_pos], le_rfl⟩ hθ.2
    rwa [sin_pi_div_two] at this
  exact ⟨mul_pos hβ hs0, by nlinarith⟩

/-- A step (mathematics): the integrand `θ ↦ 1/(Y(U(β sin θ)) − U(β sin θ)) − 1` is a.e.
measurable on `(0, π/2)` when `U` is monotone on `(0, β)`. -/
lemma l2e_aemeasurable (g : ℝ) (k : ℝ → ℝ) (hk : Measurable k) (β : ℝ) (hβ : 0 < β)
    (U : ℝ → ℝ) (hUmono : MonotoneOn U (Ioo 0 β)) :
    AEMeasurable (fun θ => 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1)
      (volume.restrict (Ioo 0 (π / 2))) := by
  have hV : AEMeasurable (fun θ => U (β * sin θ)) (volume.restrict (Ioo 0 (π / 2))) := by
    apply aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    intro θ1 h1 θ2 h2 h12
    apply hUmono (l2e_sin_mem β θ1 hβ h1) (l2e_sin_mem β θ2 hβ h2)
    have hs := strictMonoOn_sin.monotoneOn ⟨by linarith [h1.1, pi_pos], h1.2.le⟩
      ⟨by linarith [h2.1, pi_pos], h2.2.le⟩ h12
    exact mul_le_mul_of_nonneg_left hs hβ.le
  have hφ : Measurable (fun u => 1 / (rulersY g k u - u) - 1) :=
    (measurable_const.div ((l2e_measurable_rulersY g hk).sub measurable_id)).sub measurable_const
  exact hφ.comp_aemeasurable hV

/-- A step (mathematics): a bounded a.e. measurable function on `(0, π/2)` is integrable there. -/
lemma l2e_intervalIntegrable_of_bound (F : ℝ → ℝ) (C : ℝ)
    (hF : AEMeasurable F (volume.restrict (Ioo 0 (π / 2))))
    (hC : ∀ θ ∈ Ioo 0 (π / 2), |F θ| ≤ C) :
    IntervalIntegrable F volume 0 (π / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity),
    integrableOn_Ioc_iff_integrableOn_Ioo]
  exact IntegrableOn.of_bound measure_Ioo_lt_top hF.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun θ hθ => by rw [Real.norm_eq_abs]; exact hC θ hθ))

/-- A step (mathematics): `∫₀^(π/2) c·(β sin θ) dθ = c·β`. -/
lemma l2e_sin_integral (c β : ℝ) : ∫ θ in (0 : ℝ)..(π / 2), c * (β * sin θ) = c * β := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
  simp

/-- A step (mathematics): a lower bound `a·β sin θ` integrates to `a·β`. -/
lemma l2e_le_integral (F : ℝ → ℝ) (a β : ℝ) (hF : IntervalIntegrable F volume 0 (π / 2))
    (hlo : ∀ θ ∈ Ioo 0 (π / 2), a * (β * sin θ) ≤ F θ) :
    a * β ≤ ∫ θ in (0 : ℝ)..(π / 2), F θ := by
  rw [← l2e_sin_integral a β]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by positivity)
    ((continuous_const.mul (continuous_const.mul continuous_sin)).intervalIntegrable _ _) hF hlo

/-- A step (mathematics): an upper bound `b·β sin θ` integrates to `b·β`. -/
lemma l2e_integral_le (F : ℝ → ℝ) (b β : ℝ) (hF : IntervalIntegrable F volume 0 (π / 2))
    (hhi : ∀ θ ∈ Ioo 0 (π / 2), F θ ≤ b * (β * sin θ)) :
    ∫ θ in (0 : ℝ)..(π / 2), F θ ≤ b * β := by
  rw [← l2e_sin_integral b β]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) hF
    ((continuous_const.mul (continuous_const.mul continuous_sin)).intervalIntegrable _ _) hhi

/-- A step (mathematics): under the hypotheses of the enclosure, on `(0, us]`:
`1 − (1+γ₁)us − K us² ≤ 1 − (1+γ₁)u − K u² ≤ Y(u) − u`, and `1 − γ₁u − K u² ≤ Y(u)`. -/
lemma l2e_margin_enclosure (g K us : ℝ) (k : ℝ → ℝ) (hkK : ∀ u ∈ Ioc 0 us, |k u| ≤ K)
    (h1 : K * us < 1 + g) (hK0 : 0 ≤ K) {u : ℝ} (hu : u ∈ Ioc 0 us) :
    1 - (1 + g) * us - K * us ^ 2 ≤ 1 - (1 + g) * u - K * u ^ 2 ∧
    1 - (1 + g) * u - K * u ^ 2 ≤ rulersY g k u - u ∧
    1 - g * u - K * u ^ 2 ≤ rulersY g k u := by
  have hkl : -K ≤ k u := (abs_le.mp (hkK u hu)).1
  have hu0 := hu.1
  have hu1 := hu.2
  have h1g : 0 < 1 + g := lt_of_le_of_lt (mul_nonneg hK0 (hu0.le.trans hu1)) h1
  have hu2 : u ^ 2 * (-K) ≤ u ^ 2 * k u := mul_le_mul_of_nonneg_left hkl (sq_nonneg u)
  have hA : 0 ≤ (1 + g) * (us - u) := mul_nonneg h1g.le (sub_nonneg.mpr hu1)
  have hB : 0 ≤ K * ((us - u) * (us + u)) :=
    mul_nonneg hK0 (mul_nonneg (sub_nonneg.mpr hu1) (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · unfold rulersY
    nlinarith
  · unfold rulersY
    nlinarith

/-- A step (mathematics): with `m ≥ 0`, `m ≤ 1 + γ₁` and `m·D₀(us) ≤ N₀(us)`, the concave
quadratic `N₀ − m·D₀` is `≥ 0` on `[0, us]` (`N₀(t) = (1+γ₁) − Kt`, `D₀(t) = 1 − (1+γ₁)t + Kt²`). -/
lemma l2e_qMinus_floor (g K us m : ℝ) (hus : 0 < us) (hK0 : 0 ≤ K) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1 + g) (hm2 : m * (1 - (1 + g) * us + K * us ^ 2) ≤ (1 + g) - K * us) {t : ℝ}
    (ht : t ∈ Icc 0 us) :
    m * (1 - (1 + g) * t + K * t ^ 2) ≤ (1 + g) - K * t := by
  have key : us * ((1 + g) - K * t - m * (1 - (1 + g) * t + K * t ^ 2)) =
      (us - t) * ((1 + g) - m) + t * ((1 + g) - K * us - m * (1 - (1 + g) * us + K * us ^ 2))
        + m * K * t * us * (us - t) := by ring
  have h0 : 0 ≤ (us - t) * ((1 + g) - m) := mul_nonneg (by linarith [ht.2]) (by linarith)
  have h1 : 0 ≤ t * ((1 + g) - K * us - m * (1 - (1 + g) * us + K * us ^ 2)) :=
    mul_nonneg ht.1 (by linarith)
  have h2 : 0 ≤ m * K * t * us * (us - t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm0 hK0) ht.1) hus.le) (sub_nonneg.mpr ht.2)
  have h3 : 0 ≤ us * ((1 + g) - K * t - m * (1 - (1 + g) * t + K * t ^ 2)) := by
    rw [key]; linarith
  by_contra hc
  push Not at hc
  have : us * ((1 + g) - K * t - m * (1 - (1 + g) * t + K * t ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg hus (by linarith)
  linarith

/-- A step (mathematics): under the hypotheses of the bound for `γ₁ ≤ −1`, on `(0, us]`:
`1 − K us² ≤ Y(u) − u`, `1 − K us² ≤ Y(u)` and `1 − (Y(u) − u) ≤ K u²`. -/
lemma l2e_margin_slope (g K us : ℝ) (k : ℝ → ℝ) (hkK : ∀ u ∈ Ioc 0 us, |k u| ≤ K)
    (hg : g ≤ -1) (hK0 : 0 ≤ K) {u : ℝ} (hu : u ∈ Ioc 0 us) :
    1 - K * us ^ 2 ≤ rulersY g k u - u ∧ 1 - K * us ^ 2 ≤ rulersY g k u ∧
    1 - (rulersY g k u - u) ≤ K * u ^ 2 := by
  have hkl : -K ≤ k u := (abs_le.mp (hkK u hu)).1
  have hu0 := hu.1
  have hu1 := hu.2
  have hu2 : u ^ 2 * (-K) ≤ u ^ 2 * k u := mul_le_mul_of_nonneg_left hkl (sq_nonneg u)
  have hsq : u ^ 2 ≤ us ^ 2 := by nlinarith
  have hKsq : K * u ^ 2 ≤ K * us ^ 2 := mul_le_mul_of_nonneg_left hsq hK0
  have hgu : 0 ≤ -(1 + g) * u := mul_nonneg (by linarith) hu0.le
  refine ⟨?_, ?_, ?_⟩
  · unfold rulersY
    nlinarith
  · unfold rulersY
    nlinarith
  · unfold rulersY
    nlinarith

/-- **The ray's inverse `U` exists, for every rulers of the class** (a step of L2 (ii) and
L2 (iv)). For every `γ₁`, `K`, `0 < u₀ ≤ u*` and every measurable `k` with `|k| ≤ K` and
`Y(u) − u > 0` on `(0, u*]`, `Y = 1 − γ₁u + u²k(u)`, there is `U` with `U(w) ∈ (0, u₀]` and
`U(w)·e^(−Λ(U(w))) = w` for every `w ∈ (0, β)`, `β = u₀·e^(−Λ(u₀))` (the intermediate value theorem
on `W(u) = u·e^(−Λ(u))`, continuous on `[0, u₀]` with `W(0) = 0`). So the enclosures, stated for
every such `U`, are not empty. Mathematics. Class (G3): every `γ₁`, `K`, `u*`, `u₀`, measurable `k`;
no special place. Gate: G3 GENERAL; G7 needed (no enclosure is empty); G8 a step. -/
theorem light_turn_inverse_exists (g K us u0 : ℝ) (k : ℝ → ℝ) (hu0 : 0 < u0) (hus : u0 ≤ us)
    (hk : Measurable k) (hkK : ∀ u ∈ Ioc 0 us, |k u| ≤ K)
    (hYu : ∀ u ∈ Ioc 0 us, 0 < rulersY g k u - u) :
    ∃ U : ℝ → ℝ, ∀ w ∈ Ioo 0 (u0 * exp (-lam (rulersY g k) u0)),
      U w ∈ Ioc 0 u0 ∧ U w * exp (-lam (rulersY g k) (U w)) = w := by
  have hus0 : 0 < us := hu0.trans_le hus
  obtain ⟨y, hy, hY⟩ := l2e_Y_lower g K us k hkK (fun u hu => by linarith [hYu u hu])
  have hI : IntegrableOn (fun t => 1 / rulersY g k t) (uIcc 0 us) := by
    rw [uIcc_of_le hus0.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (l2e_intervalIntegrable g us y k hk hy hY le_rfl hus0.le le_rfl).1
  have hcont : ContinuousOn (lam (rulersY g k)) (Icc 0 us) := by
    have := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hus0.le] at this
    exact this
  have hWc : ContinuousOn (fun u => u * exp (-lam (rulersY g k) u)) (Icc 0 u0) :=
    continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (hcont.mono (Icc_subset_Icc_right hus)).neg)
  have hW0 : (fun u => u * exp (-lam (rulersY g k) u)) 0 = 0 := by simp
  refine ⟨Function.invFunOn (fun u => u * exp (-lam (rulersY g k) u)) (Ioo 0 u0),
    fun w hw => ?_⟩
  have hex : ∃ u ∈ Ioo 0 u0, (fun u => u * exp (-lam (rulersY g k) u)) u = w := by
    have := intermediate_value_Ioo hu0.le hWc
    simp only [zero_mul] at this
    exact this hw
  obtain ⟨hmem, heq⟩ := Function.invFunOn_pos hex
  exact ⟨Ioo_subset_Ioc_self hmem, heq⟩

/-- Under the hypotheses of `light_turn_enclosure`, the inverse `U` exists (so that theorem is not
empty): `Y(u) − u ≥ 1 − (1+γ₁)u* − K u*² > 0` on `(0, u*]`. Mathematics. -/
theorem light_turn_enclosure_inverse_exists (g K us u0 : ℝ) (k : ℝ → ℝ) (hu0 : 0 < u0)
    (hus : u0 ≤ us) (hk : Measurable k) (hkK : ∀ u ∈ Ioc 0 us, |k u| ≤ K)
    (h1 : K * us < 1 + g) (h2 : 0 < 1 - (1 + g) * us - K * us ^ 2) :
    ∃ U : ℝ → ℝ, ∀ w ∈ Ioo 0 (u0 * exp (-lam (rulersY g k) u0)),
      U w ∈ Ioc 0 u0 ∧ U w * exp (-lam (rulersY g k) (U w)) = w := by
  have hus0 : 0 < us := hu0.trans_le hus
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hkK us ⟨hus0, le_rfl⟩)
  refine light_turn_inverse_exists g K us u0 k hu0 hus hk hkK (fun u hu => ?_)
  have := l2e_margin_enclosure g K us k hkK h1 hK0 hu
  linarith [this.1, this.2.1]

/-- Under the hypotheses of `light_turn_bound_slope_le_minus_one`, the inverse `U` exists:
`Y(u) − u ≥ 1 − K u*² > 0` on `(0, u*]`. Mathematics. -/
theorem light_turn_bound_slope_le_minus_one_inverse_exists (g K us u0 : ℝ) (k : ℝ → ℝ)
    (hu0 : 0 < u0) (hus : u0 ≤ us) (hk : Measurable k) (hkK : ∀ u ∈ Ioc 0 us, |k u| ≤ K)
    (hg : g ≤ -1) (hK : K * us ^ 2 < 1) :
    ∃ U : ℝ → ℝ, ∀ w ∈ Ioo 0 (u0 * exp (-lam (rulersY g k) u0)),
      U w ∈ Ioc 0 u0 ∧ U w * exp (-lam (rulersY g k) (U w)) = w := by
  have hus0 : 0 < us := hu0.trans_le hus
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hkK us ⟨hus0, le_rfl⟩)
  refine light_turn_inverse_exists g K us u0 k hu0 hus hk hkK (fun u hu => ?_)
  have := l2e_margin_slope g K us k hkK hg hK0 hu
  linarith [this.1]

/-- **L2 (ii). The turn of each ray, enclosed, for every rulers whose second coefficient is
bounded** (`RULERS_ALL.md`, R3; Document 12, 3.5 (iv′)).

For every `γ₁` (`g`), every `K` and `u* ≥ u₀ > 0` (`us`, `u0`) with `1 + γ₁ > K·u*` (`h1`) and
`1 − (1 + γ₁)u* − K·u*² > 0` (`h2`), every measurable `k` (`hk`) with `|k| ≤ K` on `(0, u*]` (`hkK`:
the class 𝒴(γ₁, K, u*), the second coefficient bounded from infinite distance to `u*`), and every `U`
with `U(w) ∈ (0, u₀]` and `U(w)·e^(−Λ(U(w))) = w` on `(0, β)`, `β = u₀·e^(−Λ(u₀))` (`hU`: the inverse
for the ray whose closest approach is at `u₀`; it exists, `light_turn_enclosure_inverse_exists`):
`2β·min(1 + γ₁, q₋(u*)) ≤ δ ≤ 2β·q₊(u*)·e^(Λ₊(u*))`, with `δ = 2∫₀^{π/2}[1/(Y(U) − U) − 1] dθ` the
ray's total turn (`light_turn_representation`, which asks `Y` continuous on `(0, u₀]`, as the class
of the paths, `free_path`, does; for a `k` that is only measurable the inequality holds for the
integral as stated), `q₋(t) = ((1 + γ₁) − Kt)/(1 − (1 + γ₁)t + Kt²)`,
`q₊(t) = ((1 + γ₁) + Kt)/(1 − (1 + γ₁)t − Kt²)`, `Λ₊(t) = ∫₀ᵗ dx/(1 − γ₁x − Kx²)`. So the ray's local
coefficient `c = δ/(2β)` lies in `[min(1 + γ₁, q₋(u*)), q₊(u*)·e^(Λ₊(u*))]`, and the part `k` adds grows
as `K·u*`. Every bound is an inequality that holds, not a truncated series; of `k` nothing but its
measurability and its bound is used. Mathematics.

Class (G3): every `γ₁`, `K`, `u*`, every ray with its closest approach at `u₀ ≤ u*`, every measurable
`k` of the bound; no number, no special place (there is no difference between inside and outside L).
Which of Einstein's objects it tests: object (2), through `f = e^(−Λ)`. The premise of general
relativity it bears on: module text. Gate: G1 Document 12, 3.5 (iv′) (Cassini read at its rays, R-b);
G2 none on file; G3 GENERAL in the rulers; G4 pass; G5 answers "other rulers might fit both" (REV-DOC9
section 7 item 5) by the general statement; G6 at `K = 0` gives the family's enclosure; G7 needed
(R-b's thresholds); G8 N; G9 the derivation's R3. -/
theorem light_turn_enclosure (g K us u0 : ℝ) (k : ℝ → ℝ) (hu0 : 0 < u0) (hus : u0 ≤ us)
    (hk : Measurable k) (hkK : ∀ u ∈ Ioc 0 us, |k u| ≤ K)
    (h1 : K * us < 1 + g) (h2 : 0 < 1 - (1 + g) * us - K * us ^ 2)
    (U : ℝ → ℝ)
    (hU : ∀ w ∈ Ioo 0 (u0 * exp (-lam (rulersY g k) u0)),
      U w ∈ Ioc 0 u0 ∧ U w * exp (-lam (rulersY g k) (U w)) = w) :
    2 * (u0 * exp (-lam (rulersY g k) u0)) * min (1 + g) (qMinus g K us) ≤
        2 * ∫ θ in (0 : ℝ)..(π / 2),
          (1 / (rulersY g k (U (u0 * exp (-lam (rulersY g k) u0) * sin θ))
            - U (u0 * exp (-lam (rulersY g k) u0) * sin θ)) - 1) ∧
      2 * ∫ θ in (0 : ℝ)..(π / 2),
          (1 / (rulersY g k (U (u0 * exp (-lam (rulersY g k) u0) * sin θ))
            - U (u0 * exp (-lam (rulersY g k) u0) * sin θ)) - 1) ≤
        2 * (u0 * exp (-lam (rulersY g k) u0)) * qPlus g K us * exp (lamPlus g K us) := by
  have hus0 : 0 < us := hu0.trans_le hus
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hkK us ⟨hus0, le_rfl⟩)
  have h1g : 0 < 1 + g := lt_of_le_of_lt (mul_nonneg hK0 hus0.le) h1
  have hmar := fun u (hu : u ∈ Ioc 0 us) => l2e_margin_enclosure g K us k hkK h1 hK0 hu
  have hYlow : ∀ u ∈ Ioc 0 us, 1 - (1 + g) * us - K * us ^ 2 ≤ rulersY g k u := by
    intro u hu
    have := hmar u hu
    linarith [hu.1]
  have hYu : ∀ u ∈ Ioc 0 us, u < rulersY g k u := by
    intro u hu
    have := hmar u hu
    linarith
  -- the positivity of `P(x) = 1 − γ₁x − K x²` on `[0, us]`
  have hPpos : ∀ x ∈ Icc 0 us, 0 < 1 - g * x - K * x ^ 2 := by
    intro x hx
    have hA : 0 ≤ (1 + g) * (us - x) := mul_nonneg h1g.le (sub_nonneg.mpr hx.2)
    have hB : 0 ≤ K * ((us - x) * (us + x)) :=
      mul_nonneg hK0 (mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
    nlinarith [hx.1]
  have hPc : Continuous (fun x : ℝ => 1 - g * x - K * x ^ 2) := by fun_prop
  have hPcont : ContinuousOn (fun x : ℝ => 1 / (1 - g * x - K * x ^ 2)) (Icc 0 us) :=
    ContinuousOn.div continuousOn_const hPc.continuousOn (fun x hx => (hPpos x hx).ne')
  -- `Λ ≥ 0` and `Λ ≤ Λ₊(us)` on `(0, us]`
  have hLnn : ∀ u ∈ Ioc 0 us, 0 ≤ lam (rulersY g k) u := fun u hu =>
    l2e_lam_nonneg g us _ k h2 hYlow ⟨hu.1.le, hu.2⟩
  have hLup : ∀ u ∈ Ioc 0 us, lam (rulersY g k) u ≤ lamPlus g K us := by
    intro u hu
    unfold lam lamPlus
    calc ∫ t in (0 : ℝ)..u, 1 / rulersY g k t
        ≤ ∫ t in (0 : ℝ)..u, 1 / (1 - g * t - K * t ^ 2) := by
          apply intervalIntegral.integral_mono_on hu.1.le
            (l2e_intervalIntegrable g us _ k hk h2 hYlow le_rfl hu.1.le hu.2)
            ((hPcont.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1.le)
          intro t ht
          rcases eq_or_lt_of_le ht.1 with h | h
          · subst h
            simp [l2e_rulersY_zero]
          · have htm : t ∈ Ioc 0 us := ⟨h, ht.2.trans hu.2⟩
            exact one_div_le_one_div_of_le (hPpos t ⟨h.le, htm.2⟩) (hmar t htm).2.2
      _ ≤ ∫ t in (0 : ℝ)..us, 1 / (1 - g * t - K * t ^ 2) := by
          apply intervalIntegral.integral_mono_interval le_rfl hu.1.le hu.2
          · exact ae_restrict_of_forall_mem measurableSet_Ioc
              (fun x hx => (one_div_pos.mpr (hPpos x ⟨hx.1.le, hx.2⟩)).le)
          · exact hPcont.intervalIntegrable_of_Icc hus0.le
  -- the constants
  have hD0us : 0 < 1 - (1 + g) * us + K * us ^ 2 := by nlinarith [sq_nonneg us]
  have hqm : 0 < qMinus g K us := div_pos (by linarith) hD0us
  have hm0 : 0 ≤ min (1 + g) (qMinus g K us) := le_min h1g.le hqm.le
  have hm1 : min (1 + g) (qMinus g K us) ≤ 1 + g := min_le_left _ _
  have hm2 : min (1 + g) (qMinus g K us) * (1 - (1 + g) * us + K * us ^ 2) ≤ (1 + g) - K * us := by
    have : min (1 + g) (qMinus g K us) ≤ qMinus g K us := min_le_right _ _
    unfold qMinus at this
    rwa [le_div_iff₀ hD0us] at this
  have hqp : 0 ≤ qPlus g K us := div_nonneg (by nlinarith) h2.le
  have hM0 : 0 ≤ qPlus g K us * exp (lamPlus g K us) := mul_nonneg hqp (exp_pos _).le
  -- the ray's constant and the monotone inverse
  set β := u0 * exp (-lam (rulersY g k) u0) with hβ
  have hβ0 : 0 < β := mul_pos hu0 (exp_pos _)
  have hWmono := l2e_W_mono g us _ k hk h2 hYlow hYu
  have hUmono : MonotoneOn U (Ioo 0 β) :=
    l2e_U_mono (fun u => u * exp (-lam (rulersY g k) u)) (Ioc 0 us) (Ioo 0 β) hWmono U
      (fun w hw => ⟨⟨(hU w hw).1.1, (hU w hw).1.2.trans hus⟩, (hU w hw).2⟩)
  -- the pointwise enclosure
  have hpt : ∀ θ ∈ Ioo 0 (π / 2),
      min (1 + g) (qMinus g K us) * (β * sin θ) ≤
        1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1 ∧
      1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1 ≤
        qPlus g K us * exp (lamPlus g K us) * (β * sin θ) := by
    intro θ hθ
    have hw := l2e_sin_mem β θ hβ0 hθ
    obtain ⟨huI, hueq⟩ := hU (β * sin θ) hw
    have huS : U (β * sin θ) ∈ Ioc 0 us := ⟨huI.1, huI.2.trans hus⟩
    have hu0' : 0 < U (β * sin θ) := huI.1
    have hL0 := hLnn _ huS
    have hL1 := hLup _ huS
    have hwu : β * sin θ ≤ U (β * sin θ) := l2e_w_le _ _ _ hu0'.le hL0 hueq
    have huw : U (β * sin θ) ≤ β * sin θ * exp (lamPlus g K us) := by
      calc U (β * sin θ) = β * sin θ * exp (lam (rulersY g k) (U (β * sin θ))) :=
            l2e_inv_eq _ _ _ hueq
        _ ≤ β * sin θ * exp (lamPlus g K us) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr hL1) hw.1.le
    obtain ⟨hQ1, hQ2, hQ3⟩ := hmar _ huS
    have hD : 0 < rulersY g k (U (β * sin θ)) - U (β * sin θ) := by linarith
    have hkl : -K ≤ k (U (β * sin θ)) := (abs_le.mp (hkK _ huS)).1
    have hku : k (U (β * sin θ)) ≤ K := (abs_le.mp (hkK _ huS)).2
    have hk2l : U (β * sin θ) ^ 2 * (-K) ≤ U (β * sin θ) ^ 2 * k (U (β * sin θ)) :=
      mul_le_mul_of_nonneg_left hkl (sq_nonneg _)
    have hk2u : U (β * sin θ) ^ 2 * k (U (β * sin θ)) ≤ U (β * sin θ) ^ 2 * K :=
      mul_le_mul_of_nonneg_left hku (sq_nonneg _)
    -- the upper bound `G(u) ≤ q₊(us)·u`
    have hGup : 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1 ≤
        qPlus g K us * U (β * sin θ) := by
      rw [div_sub_one hD.ne', div_le_iff₀ hD]
      have hKu : K * U (β * sin θ) ^ 2 ≤ K * (us * U (β * sin θ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [huS.2]) hK0
      have hND : 1 - (rulersY g k (U (β * sin θ)) - U (β * sin θ)) ≤
          ((1 + g) + K * us) * U (β * sin θ) := by
        unfold rulersY
        nlinarith
      have hA0 : 0 ≤ ((1 + g) + K * us) * U (β * sin θ) :=
        mul_nonneg (by nlinarith) hu0'.le
      have hQD : 1 - (1 + g) * us - K * us ^ 2 ≤ rulersY g k (U (β * sin θ)) - U (β * sin θ) := by
        linarith
      have hratio : 1 ≤ (rulersY g k (U (β * sin θ)) - U (β * sin θ)) /
          (1 - (1 + g) * us - K * us ^ 2) := by
        rw [le_div_iff₀ h2]; linarith
      calc 1 - (rulersY g k (U (β * sin θ)) - U (β * sin θ))
          ≤ ((1 + g) + K * us) * U (β * sin θ) := hND
        _ ≤ ((1 + g) + K * us) * U (β * sin θ) *
            ((rulersY g k (U (β * sin θ)) - U (β * sin θ)) /
              (1 - (1 + g) * us - K * us ^ 2)) := le_mul_of_one_le_right hA0 hratio
        _ = qPlus g K us * U (β * sin θ) * (rulersY g k (U (β * sin θ)) - U (β * sin θ)) := by
            unfold qPlus
            field_simp
    -- the lower bound `m·u ≤ G(u)`
    have hGlo : min (1 + g) (qMinus g K us) * U (β * sin θ) ≤
        1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1 := by
      rw [div_sub_one hD.ne', le_div_iff₀ hD]
      have hfloor := l2e_qMinus_floor g K us _ hus0 hK0 hm0 hm1 hm2
        (t := U (β * sin θ)) ⟨hu0'.le, huS.2⟩
      have hDD0 : rulersY g k (U (β * sin θ)) - U (β * sin θ) ≤
          1 - (1 + g) * U (β * sin θ) + K * U (β * sin θ) ^ 2 := by
        unfold rulersY
        nlinarith
      have hN : U (β * sin θ) * ((1 + g) - K * U (β * sin θ)) ≤
          1 - (rulersY g k (U (β * sin θ)) - U (β * sin θ)) := by
        unfold rulersY
        nlinarith
      have hmu : 0 ≤ min (1 + g) (qMinus g K us) * U (β * sin θ) := mul_nonneg hm0 hu0'.le
      have s1 := mul_le_mul_of_nonneg_left hDD0 hmu
      have s2 := mul_le_mul_of_nonneg_left hfloor hu0'.le
      nlinarith
    constructor
    · calc min (1 + g) (qMinus g K us) * (β * sin θ)
          ≤ min (1 + g) (qMinus g K us) * U (β * sin θ) :=
            mul_le_mul_of_nonneg_left hwu hm0
        _ ≤ _ := hGlo
    · calc 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1
          ≤ qPlus g K us * U (β * sin θ) := hGup
        _ ≤ qPlus g K us * (β * sin θ * exp (lamPlus g K us)) :=
            mul_le_mul_of_nonneg_left huw hqp
        _ = qPlus g K us * exp (lamPlus g K us) * (β * sin θ) := by ring
  -- integrability
  have hmeas := l2e_aemeasurable g k hk β hβ0 U hUmono
  have hint : IntervalIntegrable
      (fun θ => 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1) volume 0 (π / 2) := by
    apply l2e_intervalIntegrable_of_bound _ (qPlus g K us * exp (lamPlus g K us) * β) hmeas
    intro θ hθ
    have hw := l2e_sin_mem β θ hβ0 hθ
    obtain ⟨hlo, hhi⟩ := hpt θ hθ
    have hlo' : 0 ≤ 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1 :=
      le_trans (mul_nonneg hm0 hw.1.le) hlo
    rw [abs_of_nonneg hlo']
    calc _ ≤ qPlus g K us * exp (lamPlus g K us) * (β * sin θ) := hhi
      _ ≤ qPlus g K us * exp (lamPlus g K us) * β := mul_le_mul_of_nonneg_left hw.2.le hM0
  have hlow := l2e_le_integral _ _ β hint (fun θ hθ => (hpt θ hθ).1)
  have hhigh := l2e_integral_le _ _ β hint (fun θ hθ => (hpt θ hθ).2)
  constructor
  · have e : 2 * β * min (1 + g) (qMinus g K us) = 2 * (min (1 + g) (qMinus g K us) * β) := by
      ring
    rw [e]
    linarith
  · have e : 2 * β * qPlus g K us * exp (lamPlus g K us) =
        2 * (qPlus g K us * exp (lamPlus g K us) * β) := by ring
    rw [e]
    linarith

/-- **L2 (iv). The turn of a ray for slopes `γ₁ ≤ −1`** (CHECK-RALL, correction C-3: the range
where neither R2 (iii) nor R3 applies; Document 12, 3.5 (iv′)).

For every `γ₁ ≤ −1` (`hg`), every `K` and `u* ≥ u₀ > 0` with `K·u*² < 1` (`hK`), every measurable `k`
with `|k| ≤ K` on `(0, u*]` and every `U` as in `light_turn_enclosure` (it exists:
`light_turn_bound_slope_le_minus_one_inverse_exists`): the ray's total turn
`δ = 2∫₀^{π/2}[1/(Y(U) − U) − 1] dθ` (`light_turn_representation`, which asks `Y` continuous on
`(0, u₀]`, as the class of the paths, `free_path`, does; for a `k` that is only measurable the
inequality holds for the integral as stated) is at most
`2β·(K·u*/(1 − K·u*²))·e^(u*/(1 − K·u*²))`. So for
these slopes the ray's local coefficient is at most `(K·u*/(1 − K·u*²))·e^(u*/(1 − K·u*²))`.
Mathematics.

Class (G3), object and premise: as `light_turn_enclosure`; there is no difference between inside and outside L. Gate: G1 Document 12, 3.5 (iv′) (every `γ₁`, CHECK-RALL C-3); G2 none on file; G3 GENERAL in
the rulers; G4 pass; G5 pass; G6 pass; G7 needed (the least miss over every `γ₁`); G8 N; G9 CHECK-RALL
C-3. -/
theorem light_turn_bound_slope_le_minus_one (g K us u0 : ℝ) (k : ℝ → ℝ) (hu0 : 0 < u0)
    (hus : u0 ≤ us) (hk : Measurable k) (hkK : ∀ u ∈ Ioc 0 us, |k u| ≤ K) (hg : g ≤ -1)
    (hK : K * us ^ 2 < 1) (U : ℝ → ℝ)
    (hU : ∀ w ∈ Ioo 0 (u0 * exp (-lam (rulersY g k) u0)),
      U w ∈ Ioc 0 u0 ∧ U w * exp (-lam (rulersY g k) (U w)) = w) :
    2 * ∫ θ in (0 : ℝ)..(π / 2),
        (1 / (rulersY g k (U (u0 * exp (-lam (rulersY g k) u0) * sin θ))
          - U (u0 * exp (-lam (rulersY g k) u0) * sin θ)) - 1) ≤
      2 * (u0 * exp (-lam (rulersY g k) u0)) * (K * us / (1 - K * us ^ 2))
        * exp (us / (1 - K * us ^ 2)) := by
  have hus0 : 0 < us := hu0.trans_le hus
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hkK us ⟨hus0, le_rfl⟩)
  have hc : 0 < 1 - K * us ^ 2 := by linarith
  have hc1 : 1 - K * us ^ 2 ≤ 1 := by nlinarith [sq_nonneg us]
  have hmar := fun u (hu : u ∈ Ioc 0 us) => l2e_margin_slope g K us k hkK hg hK0 hu
  have hYlow : ∀ u ∈ Ioc 0 us, 1 - K * us ^ 2 ≤ rulersY g k u := fun u hu => (hmar u hu).2.1
  have hYu : ∀ u ∈ Ioc 0 us, u < rulersY g k u := by
    intro u hu
    have := (hmar u hu).1
    linarith
  have hLnn : ∀ u ∈ Ioc 0 us, 0 ≤ lam (rulersY g k) u := fun u hu =>
    l2e_lam_nonneg g us _ k hc hYlow ⟨hu.1.le, hu.2⟩
  -- `Λ(u) ≤ u*/(1 − K u*²)`
  have hLup : ∀ u ∈ Ioc 0 us, lam (rulersY g k) u ≤ us / (1 - K * us ^ 2) := by
    intro u hu
    unfold lam
    calc ∫ t in (0 : ℝ)..u, 1 / rulersY g k t ≤ ∫ t in (0 : ℝ)..u, 1 / (1 - K * us ^ 2) := by
          apply intervalIntegral.integral_mono_on hu.1.le
            (l2e_intervalIntegrable g us _ k hk hc hYlow le_rfl hu.1.le hu.2)
            intervalIntegrable_const
          intro t ht
          rcases eq_or_lt_of_le ht.1 with h | h
          · subst h
            rw [l2e_rulersY_zero, le_div_iff₀ hc]
            linarith
          · exact one_div_le_one_div_of_le hc (hYlow t ⟨h, ht.2.trans hu.2⟩)
      _ = u / (1 - K * us ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ us / (1 - K * us ^ 2) := div_le_div_of_nonneg_right hu.2 hc.le
  set M := K * us / (1 - K * us ^ 2) * exp (us / (1 - K * us ^ 2)) with hMdef
  have hKc : 0 ≤ K * us / (1 - K * us ^ 2) := div_nonneg (mul_nonneg hK0 hus0.le) hc.le
  have hM0 : 0 ≤ M := mul_nonneg hKc (exp_pos _).le
  set β := u0 * exp (-lam (rulersY g k) u0) with hβ
  have hβ0 : 0 < β := mul_pos hu0 (exp_pos _)
  have hWmono := l2e_W_mono g us _ k hk hc hYlow hYu
  have hUmono : MonotoneOn U (Ioo 0 β) :=
    l2e_U_mono (fun u => u * exp (-lam (rulersY g k) u)) (Ioc 0 us) (Ioo 0 β) hWmono U
      (fun w hw => ⟨⟨(hU w hw).1.1, (hU w hw).1.2.trans hus⟩, (hU w hw).2⟩)
  have hpt : ∀ θ ∈ Ioo 0 (π / 2),
      -1 ≤ 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1 ∧
      1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1 ≤ M * (β * sin θ) := by
    intro θ hθ
    have hw := l2e_sin_mem β θ hβ0 hθ
    obtain ⟨huI, hueq⟩ := hU (β * sin θ) hw
    have huS : U (β * sin θ) ∈ Ioc 0 us := ⟨huI.1, huI.2.trans hus⟩
    have hu0' : 0 < U (β * sin θ) := huI.1
    have hL1 := hLup _ huS
    have huw : U (β * sin θ) ≤ β * sin θ * exp (us / (1 - K * us ^ 2)) := by
      calc U (β * sin θ) = β * sin θ * exp (lam (rulersY g k) (U (β * sin θ))) :=
            l2e_inv_eq _ _ _ hueq
        _ ≤ β * sin θ * exp (us / (1 - K * us ^ 2)) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr hL1) hw.1.le
    obtain ⟨hD1, hD2, hD3⟩ := hmar _ huS
    have hD : 0 < rulersY g k (U (β * sin θ)) - U (β * sin θ) := by linarith
    constructor
    · have : 0 < 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) := one_div_pos.mpr hD
      linarith
    · have hGup : 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1 ≤
          K * us / (1 - K * us ^ 2) * U (β * sin θ) := by
        rw [div_sub_one hD.ne', div_le_iff₀ hD]
        have hKu : K * U (β * sin θ) ^ 2 ≤ K * us * U (β * sin θ) := by
          have : U (β * sin θ) ^ 2 ≤ us * U (β * sin θ) := by nlinarith [huS.2]
          nlinarith
        have hratio : 1 ≤ (rulersY g k (U (β * sin θ)) - U (β * sin θ)) / (1 - K * us ^ 2) := by
          rw [le_div_iff₀ hc]; linarith
        have hA0 : 0 ≤ K * us * U (β * sin θ) := mul_nonneg (mul_nonneg hK0 hus0.le) hu0'.le
        calc 1 - (rulersY g k (U (β * sin θ)) - U (β * sin θ))
            ≤ K * U (β * sin θ) ^ 2 := hD3
          _ ≤ K * us * U (β * sin θ) := hKu
          _ ≤ K * us * U (β * sin θ) *
              ((rulersY g k (U (β * sin θ)) - U (β * sin θ)) / (1 - K * us ^ 2)) :=
              le_mul_of_one_le_right hA0 hratio
          _ = K * us / (1 - K * us ^ 2) * U (β * sin θ) *
              (rulersY g k (U (β * sin θ)) - U (β * sin θ)) := by
              field_simp
      calc 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1
          ≤ K * us / (1 - K * us ^ 2) * U (β * sin θ) := hGup
        _ ≤ K * us / (1 - K * us ^ 2) * (β * sin θ * exp (us / (1 - K * us ^ 2))) :=
            mul_le_mul_of_nonneg_left huw hKc
        _ = M * (β * sin θ) := by rw [hMdef]; ring
  have hmeas := l2e_aemeasurable g k hk β hβ0 U hUmono
  have hint : IntervalIntegrable
      (fun θ => 1 / (rulersY g k (U (β * sin θ)) - U (β * sin θ)) - 1) volume 0 (π / 2) := by
    apply l2e_intervalIntegrable_of_bound _ (1 + M * β) hmeas
    intro θ hθ
    have hw := l2e_sin_mem β θ hβ0 hθ
    obtain ⟨hlo, hhi⟩ := hpt θ hθ
    have hMb : M * (β * sin θ) ≤ M * β := mul_le_mul_of_nonneg_left hw.2.le hM0
    have hMb0 : 0 ≤ M * β := mul_nonneg hM0 hβ0.le
    rw [abs_le]
    constructor <;> linarith
  have hhigh := l2e_integral_le _ _ β hint (fun θ hθ => (hpt θ hθ).2)
  have e : 2 * β * (K * us / (1 - K * us ^ 2)) * exp (us / (1 - K * us ^ 2)) = 2 * (M * β) := by
    rw [hMdef]; ring
  rw [e]
  linarith

/-- A member of the class of `light_turn_enclosure`: `γ₁ = 0`, `K = 0`, `k = 0`,
`u₀ = u* = 1/10`, with its inverse `U` (from `light_turn_enclosure_inverse_exists`). -/
theorem light_turn_enclosure_member :
    ∃ (g K us u0 : ℝ) (k : ℝ → ℝ) (U : ℝ → ℝ), 0 < u0 ∧ u0 ≤ us ∧ Measurable k ∧
      (∀ u ∈ Ioc 0 us, |k u| ≤ K) ∧ K * us < 1 + g ∧ 0 < 1 - (1 + g) * us - K * us ^ 2 ∧
      ∀ w ∈ Ioo 0 (u0 * exp (-lam (rulersY g k) u0)),
        U w ∈ Ioc 0 u0 ∧ U w * exp (-lam (rulersY g k) (U w)) = w := by
  obtain ⟨U, hU⟩ := light_turn_enclosure_inverse_exists 0 0 (1 / 10) (1 / 10) (fun _ => 0)
    (by norm_num) le_rfl measurable_const (fun u _ => by simp) (by norm_num) (by norm_num)
  exact ⟨0, 0, 1 / 10, 1 / 10, fun _ => 0, U, by norm_num, le_rfl, measurable_const,
    fun u _ => by simp, by norm_num, by norm_num, hU⟩

/-- A member of the class of `light_turn_bound_slope_le_minus_one`: `γ₁ = −1`, `K = 0`, `k = 0`,
`u₀ = u* = 1/10`, with its inverse `U` (from `light_turn_bound_slope_le_minus_one_inverse_exists`). -/
theorem light_turn_bound_slope_le_minus_one_member :
    ∃ (g K us u0 : ℝ) (k : ℝ → ℝ) (U : ℝ → ℝ), 0 < u0 ∧ u0 ≤ us ∧ Measurable k ∧
      (∀ u ∈ Ioc 0 us, |k u| ≤ K) ∧ g ≤ -1 ∧ K * us ^ 2 < 1 ∧
      ∀ w ∈ Ioo 0 (u0 * exp (-lam (rulersY g k) u0)),
        U w ∈ Ioc 0 u0 ∧ U w * exp (-lam (rulersY g k) (U w)) = w := by
  obtain ⟨U, hU⟩ := light_turn_bound_slope_le_minus_one_inverse_exists (-1) 0 (1 / 10) (1 / 10)
    (fun _ => 0) (by norm_num) le_rfl measurable_const (fun u _ => by simp) le_rfl (by norm_num)
  exact ⟨-1, 0, 1 / 10, 1 / 10, fun _ => 0, U, by norm_num, le_rfl, measurable_const,
    fun u _ => by simp, le_rfl, by norm_num, hU⟩

end L2E

/-! ## Part L2V3 -/

section L2V3

/-! ### L3 (i), (ii): the divided differences, and the rulers on the orbit -/

/-- A step (mathematics): the first divided difference of a constant multiple. -/
lemma l3a_dd1_smul (E : ℝ → ℝ) (c x y : ℝ) : dd1 (fun u => c * E u) x y = c * dd1 E x y := by
  unfold dd1; ring

/-- A step (mathematics): the second divided difference of a constant multiple. -/
lemma l3a_dd2_smul (E : ℝ → ℝ) (c a p u : ℝ) :
    dd2 (fun u => c * E u) a p u = c * dd2 E a p u := by
  unfold dd2; rw [l3a_dd1_smul, l3a_dd1_smul]; ring

/-- A step (mathematics): `Π` is unchanged when `E` is multiplied by a constant other than zero. -/
lemma l3a_orbitPi_smul (E : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (a p u : ℝ) :
    orbitPi (fun u => c * E u) a p u = orbitPi E a p u := by
  unfold orbitPi
  rw [l3a_dd1_smul, l3a_dd2_smul]
  congr 1
  rw [show (a + p) * (c * dd2 E a p u) = c * ((a + p) * dd2 E a p u) by ring]
  exact mul_div_mul_left _ _ hc

/-- A step (mathematics): `Π(u)` uses `E` only at `a`, `p` and `u`. -/
lemma l3a_orbitPi_congr (E E' : ℝ → ℝ) (a p u : ℝ) (ha : E a = E' a) (hp : E p = E' p)
    (hu : E u = E' u) : orbitPi E a p u = orbitPi E' a p u := by
  unfold orbitPi dd2 dd1; rw [ha, hp, hu]

/-- A step (mathematics): if `E = E'` on `[a, p]`, then `Π` of the two agrees at every `u` of
`[a, p]`. -/
lemma l3a_orbitPi_congr_on (E E' : ℝ → ℝ) {a p u : ℝ} (hap : a ≤ p)
    (h : ∀ x ∈ Icc a p, E x = E' x) (hu : u ∈ Icc a p) : orbitPi E a p u = orbitPi E' a p u :=
  l3a_orbitPi_congr E E' a p u (h a ⟨le_rfl, hap⟩) (h p ⟨hap, le_rfl⟩) (h u hu)

/-- A step (mathematics): `u(χ)` lies in `[a, p]` for every `χ`. -/
lemma l3a_orbitU_mem {a p : ℝ} (hap : a ≤ p) (χ : ℝ) : orbitU a p χ ∈ Icc a p := by
  unfold orbitU
  have h1 := neg_one_le_cos χ
  have h2 := cos_le_one χ
  have hpa : 0 ≤ p - a := sub_nonneg.2 hap
  constructor
  · nlinarith [mul_nonneg hpa (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg hpa (by linarith : (0 : ℝ) ≤ cos χ + 1)]

/-- **L3 (i). The orbit's equation in Newton's form** (`RULERS_ALL.md`, R2 (i), steps 2 and 3;
the deriver's scratch theorems `orbit_constant_from_turning_points` and `orbit_newton_form`, widened
to every `u`).

For every function `E` and all reals `A`, `B`, `a < p` with `a + p ≠ 0` (`hsum`), if
`A·E(a) − B − a² = 0` and `A·E(p) − B − p² = 0` (`ha`, `hp`: the two turning points of
`P(u) = A·E(u) − B − u²`; P-paths: `(du/dψ)² = Y²·P`, `E = 1/f²`, `A = ε²/λ²`, `B = 1/λ²`), then
`A·E[a, p] = a + p`, and at every `u`, `A·E(u) − B − u² = (p − u)(u − a)·Π(u)`,
`Π(u) = 1 − (a + p)·E[a, p, u]/E[a, p]` (`orbitPi`). With `du/√((p − u)(u − a)) = dχ` (R2 (i) step 4)
the turn per revolution is `Θ = 2∫₀^π [1/(Y(u)·√Π(u)) − 1] dχ`,
`u = (a + p)/2 − ((p − a)/2)·cos χ` (`orbitTurn`). Mathematics. This statement carries steps 2 and 3
of R2 (i). Step 1 (the orbit's equation `(du/dψ)² = Y²·P` from the paths: P-paths, a physics proof
with no Lean of its own) and step 4 (the change of variable from `u` to `χ`) are not proved in this
file: `orbitTurn` is the definition of the turn that they give.

Class (G3): every `E`, every pair of turning points, every `u`; no number but those Newton's form
produces, no special place (there is no difference between inside and outside L). Which of
Einstein's objects it tests: none (an identity for every clock rate). Gate: G1 Document 12,
3.5 (iv′) (Mercury's turn); G2 none on file; G3 GENERAL; G4 pass; G5 pass; G6 widens the deriver's
scratch to `u = a` and `u = p`; G7 needed (the form of the turn); G8 N; G9 the derivation's
R2 (i). -/
theorem orbit_turn_divided_difference (E : ℝ → ℝ) (A B a p u : ℝ) (hap : a < p)
    (hsum : a + p ≠ 0) (ha : A * E a - B - a ^ 2 = 0) (hp : A * E p - B - p ^ 2 = 0) :
    A * dd1 E a p = a + p ∧ A * E u - B - u ^ 2 = (p - u) * (u - a) * orbitPi E a p u := by
  have hpa : p - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hap)
  have h1 : A * dd1 E a p = a + p := by
    unfold dd1
    field_simp
    linear_combination hp - ha
  refine ⟨h1, ?_⟩
  have hd : dd1 E a p ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact hsum h1.symm
  have hPi : orbitPi E a p u = 1 - A * dd2 E a p u := by
    unfold orbitPi
    rw [← h1]
    field_simp
  rw [hPi]
  by_cases hua : u = a
  · rw [hua, ha]; ring
  by_cases hup : u = p
  · rw [hup, hp]; ring
  have hpu : p - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hup)
  have hua' : u - a ≠ 0 := sub_ne_zero.mpr hua
  have h2 : (p - u) * (u - a) * (1 - A * dd2 E a p u) =
      ((p - u) * (u - a) * (p - a) - A * ((E p - E u) * (u - a) - (E u - E a) * (p - u))) /
        (p - a) := by
    unfold dd2 dd1
    field_simp
  rw [h2, eq_div_iff hpa]
  linear_combination (u - a) * hp + (p - u) * ha

/-- **L3 (ii). Only the rulers across the orbit enter its turn** (`RULERS_ALL.md`, R2 (ii)).

For every `Y`, `Y′`, `E`, every `c ≠ 0` and `a ≤ p` with `1/Y` integrable on `(0, a)` and on
`(a, p)` (`hint0`, `hint`): (a) the turn is unchanged when `E` is multiplied by `c` (the divided
differences are linear in `E`); (b) with `E = 1/f² = e^(2Λ)` (the one fixed number: `f = e^(−Λ)`;
object (2), IMPORT, comparison side, the premise under test) the
turn is the one with `Ẽ(u) = e^(2∫ₐᵘ dt/Y)`, normalized at `a` (`orbitE`); (c) if `Y = Y′` on
`[a, p]`, their turns with `Ẽ` agree. So the turn per revolution depends on the rulers only across
the orbit, `[a, p]`, not between the orbit and infinite distance. Mathematics.

Class (G3): every rulers, every `E`, every interval; no number, no special place (there is no difference between inside and outside L). Which of Einstein's objects it tests: object (2), through
`E = e^(2Λ)` in (b). Gate: G1 Document 12, 3.5 (iv′) (R-a asks `|k| ≤ K` across Mercury's orbit
only); G2 none on file; G3 GENERAL; G4 pass; G5 pass; G6 pass; G7 needed (R-a's class); G8 N; G9 the
derivation's R2 (ii). -/
theorem orbit_turn_rulers_on_orbit (Y Y' E : ℝ → ℝ) (c a p : ℝ) (hc : c ≠ 0) (hap : a ≤ p)
    (hint0 : IntervalIntegrable (fun t => 1 / Y t) volume 0 a)
    (hint : IntervalIntegrable (fun t => 1 / Y t) volume a p) :
    orbitTurn Y (fun u => c * E u) a p = orbitTurn Y E a p ∧
    orbitTurn Y (fun u => exp (2 * lam Y u)) a p = orbitTurn Y (orbitE Y a) a p ∧
    ((∀ u ∈ Icc a p, Y u = Y' u) →
      orbitTurn Y (orbitE Y a) a p = orbitTurn Y' (orbitE Y' a) a p) := by
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun χ => 1 / (Y (orbitU a p χ) *
        sqrt (orbitPi (fun u => c * E u) a p (orbitU a p χ))) - 1) =
        fun χ => 1 / (Y (orbitU a p χ) * sqrt (orbitPi E a p (orbitU a p χ))) - 1 := by
      funext χ
      rw [l3a_orbitPi_smul E hc]
    unfold orbitTurn
    rw [hfun]
  · have hE : ∀ u ∈ Icc a p, exp (2 * lam Y u) = exp (2 * lam Y a) * orbitE Y a u := by
      intro u hu
      have hau : IntervalIntegrable (fun t => 1 / Y t) volume a u := by
        refine hint.mono_set ?_
        rw [uIcc_of_le hu.1, uIcc_of_le hap]
        exact Icc_subset_Icc le_rfl hu.2
      unfold lam orbitE
      rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hau, ← exp_add, mul_add]
    have hfun : (fun χ => 1 / (Y (orbitU a p χ) *
        sqrt (orbitPi (fun u => exp (2 * lam Y u)) a p (orbitU a p χ))) - 1) =
        fun χ => 1 / (Y (orbitU a p χ) * sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ))) - 1 := by
      funext χ
      have hu := l3a_orbitU_mem hap χ
      rw [l3a_orbitPi_congr_on (fun u => exp (2 * lam Y u))
        (fun u => exp (2 * lam Y a) * orbitE Y a u) hap (fun x hx => hE x hx) hu,
        l3a_orbitPi_smul (orbitE Y a) (exp_pos (2 * lam Y a)).ne' a p (orbitU a p χ)]
    unfold orbitTurn
    rw [hfun]
  · intro hYY
    have hE : ∀ u ∈ Icc a p, orbitE Y a u = orbitE Y' a u := by
      intro u hu
      unfold orbitE
      rw [intervalIntegral.integral_congr (g := fun t => 1 / Y' t) (fun t ht => ?_)]
      rw [uIcc_of_le hu.1] at ht
      show 1 / Y t = 1 / Y' t
      rw [hYY t ⟨ht.1, ht.2.trans hu.2⟩]
    have hfun : (fun χ => 1 / (Y (orbitU a p χ) *
        sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ))) - 1) =
        fun χ => 1 / (Y' (orbitU a p χ) * sqrt (orbitPi (orbitE Y' a) a p (orbitU a p χ))) - 1 := by
      funext χ
      have hu := l3a_orbitU_mem hap χ
      rw [hYY _ hu, l3a_orbitPi_congr_on (orbitE Y a) (orbitE Y' a) hap hE hu]
    unfold orbitTurn
    rw [hfun]

/-! ### L2 (iii): the variable's form, `f = Y = √(1 − 2u)` -/

/-- A step (mathematics): `u ↦ u√(1 − 2u)` does not decrease on `[0, 1/3]`. -/
lemma l2v_phi_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 3) :
    x * sqrt (1 - 2 * x) ≤ y * sqrt (1 - 2 * y) := by
  have h1 : 0 ≤ 1 - 2 * x := by linarith
  have h2 : 0 ≤ 1 - 2 * y := by linarith
  have hy0 : 0 ≤ y := hx.trans hxy
  have hA : 0 ≤ x * sqrt (1 - 2 * x) := mul_nonneg hx (sqrt_nonneg _)
  have hB : 0 ≤ y * sqrt (1 - 2 * y) := mul_nonneg hy0 (sqrt_nonneg _)
  rw [← pow_le_pow_iff_left₀ hA hB two_ne_zero, mul_pow, mul_pow, sq_sqrt h1, sq_sqrt h2]
  have hbr : 0 ≤ (x + y) - 2 * (x ^ 2 + x * y + y ^ 2) := by
    nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ 1 / 3 - x),
      mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ 1 / 3 - y),
      mul_nonneg hx (by linarith : (0 : ℝ) ≤ 1 / 3 - y),
      mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ 1 / 3 - x)]
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) hbr]

/-- A step (mathematics): for `0 < u < 1/3`, with `t = √(1 − 2u)`,
`(t/(1 − 3u) − 1)/u = 2(1 + 3t)/((3t² − 1)(1 + t))`. -/
lemma l2v_ratio {u : ℝ} (hu : 0 < u) (hu3 : u < 1 / 3) :
    (sqrt (1 - 2 * u) / (1 - 3 * u) - 1) / u =
      2 * (1 + 3 * sqrt (1 - 2 * u)) /
        ((3 * sqrt (1 - 2 * u) ^ 2 - 1) * (1 + sqrt (1 - 2 * u))) := by
  have ht2 : sqrt (1 - 2 * u) ^ 2 = 1 - 2 * u := sq_sqrt (by linarith)
  have ht0 : 0 ≤ sqrt (1 - 2 * u) := sqrt_nonneg _
  have h3 : 1 - 3 * u ≠ 0 := (by linarith : (0 : ℝ) < 1 - 3 * u).ne'
  have hd1 : 3 * sqrt (1 - 2 * u) ^ 2 - 1 ≠ 0 := by rw [ht2]; linarith
  have hd2 : 1 + sqrt (1 - 2 * u) ≠ 0 := by linarith
  rw [div_sub_one h3, div_div, div_eq_div_iff (mul_ne_zero h3 hu.ne') (mul_ne_zero hd1 hd2)]
  linear_combination (3 * sqrt (1 - 2 * u) ^ 2 + 9 * sqrt (1 - 2 * u) * u + 3 * u - 1) * ht2

/-- A step (mathematics): `G(u)/u`, `G(u) = √(1 − 2u)/(1 − 3u) − 1`, does not decrease on
`(0, 1/3)`. -/
lemma l2v_ratio_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv3 : v < 1 / 3) :
    (sqrt (1 - 2 * u) / (1 - 3 * u) - 1) / u ≤ (sqrt (1 - 2 * v) / (1 - 3 * v) - 1) / v := by
  have hv : 0 < v := hu.trans_le huv
  rw [l2v_ratio hu (huv.trans_lt hv3), l2v_ratio hv hv3]
  have ht2 : sqrt (1 - 2 * u) ^ 2 = 1 - 2 * u := sq_sqrt (by linarith)
  have hs2 : sqrt (1 - 2 * v) ^ 2 = 1 - 2 * v := sq_sqrt (by linarith)
  have ht0 : 0 ≤ sqrt (1 - 2 * u) := sqrt_nonneg _
  have hs0 : 0 ≤ sqrt (1 - 2 * v) := sqrt_nonneg _
  have hst : sqrt (1 - 2 * v) ≤ sqrt (1 - 2 * u) := sqrt_le_sqrt (by linarith)
  have hd1 : 0 < (3 * sqrt (1 - 2 * u) ^ 2 - 1) * (1 + sqrt (1 - 2 * u)) := by
    apply mul_pos
    · rw [ht2]; linarith
    · linarith
  have hd2 : 0 < (3 * sqrt (1 - 2 * v) ^ 2 - 1) * (1 + sqrt (1 - 2 * v)) := by
    apply mul_pos
    · rw [hs2]; linarith
    · linarith
  rw [div_le_div_iff₀ hd1 hd2]
  set t := sqrt (1 - 2 * u)
  set s := sqrt (1 - 2 * v)
  have hB : 0 ≤ 3 * (t ^ 2 + t * s + s ^ 2) + 3 * (t + s) + 2 + 9 * s * t * (t + s) + 9 * s * t := by
    positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hst) hB]

/-- A step (mathematics): for `0 < u < 1/3`, `G(u) ≥ 2u`. -/
lemma l2v_G_ge {u : ℝ} (hu : 0 < u) (hu3 : u < 1 / 3) :
    2 * u ≤ sqrt (1 - 2 * u) / (1 - 3 * u) - 1 := by
  have h3 : 0 < 1 - 3 * u := by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ h3]
  have ht2 : sqrt (1 - 2 * u) ^ 2 = 1 - 2 * u := sq_sqrt (by linarith)
  have ht0 : 0 ≤ sqrt (1 - 2 * u) := sqrt_nonneg _
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hpoly : 0 ≤ u ^ 2 * (11 - 12 * u - 36 * u ^ 2) :=
    mul_nonneg (sq_nonneg u) (by nlinarith)
  nlinarith [mul_pos (sub_pos.2 hlt)
    (by linarith : (0 : ℝ) < (2 * u + 1) * (1 - 3 * u) + sqrt (1 - 2 * u))]

/-- **L2 (iii). The variable's turn, enclosed** (`RULERS_ALL.md`, R3′: the bound used by the
reading R-b for the comparison side's own part beyond the first power of `u`).

For every `u₀ > 0` and `u* ≥ u₀` with `u* < 1/3`, with `f = Y = √(1 − 2u)` (the variable: A3.3 with
the clock step gives `d(f²)/du = −2f/Y`, and with the rulers `Y = f`, the rulers `ds/f` of
`REAL_SYSTEMS.md` section 2 (`RULERS_ALL.md` 2.2), it gives `f² = 1 − 2u`, `RULERS_ALL.md` 2.1),
`β = u₀·f(u₀)`, and every `U` with
`U(w) ∈ (0, u₀]` and `U(w)·√(1 − 2U(w)) = w` on `(0, β)`:
`2β·2 ≤ 2∫₀^{π/2}[√(1 − 2U)/(1 − 3U) − 1] dθ ≤ 2β·(2 + Δ_var(u*))`,
`Δ_var(u) = (√(1 − 2u)/(1 − 3u) − 1)/(u√(1 − 2u)) − 2`, `U = U(β sin θ)`. The integral is the variable's
turn by the steps of R1′ (`light_turn_representation_every_clock` with `f′ = −f/(1 − 2u)`, by
substitution; not stated here). Mathematics.

Class (G3): every `u* < 1/3`, every ray with its closest approach at `u₀ ≤ u*`; no number but those the
variable's form produces, no special place (there is no difference between inside and outside L).
Which of Einstein's objects it tests: none; it bounds the comparison side's own part (R-b, P10 of
the derivation). Gate: G1 Document 12, 3.5 (iv′), R-b; G2 none on file; G3 GENERAL; G4 pass; G5 pass;
G6 pass; G7 needed (R-b's lower end); G8 N; G9 the derivation's R3′. -/
theorem light_turn_enclosure_variable (us u0 : ℝ) (hu0 : 0 < u0) (hus : u0 ≤ us)
    (hus3 : us < 1 / 3) (U : ℝ → ℝ)
    (hU : ∀ w ∈ Ioo 0 (u0 * sqrt (1 - 2 * u0)),
      U w ∈ Ioc 0 u0 ∧ U w * sqrt (1 - 2 * U w) = w) :
    2 * (u0 * sqrt (1 - 2 * u0)) * 2 ≤
        2 * ∫ θ in (0 : ℝ)..(π / 2),
          (sqrt (1 - 2 * U (u0 * sqrt (1 - 2 * u0) * sin θ))
            / (1 - 3 * U (u0 * sqrt (1 - 2 * u0) * sin θ)) - 1) ∧
      2 * ∫ θ in (0 : ℝ)..(π / 2),
          (sqrt (1 - 2 * U (u0 * sqrt (1 - 2 * u0) * sin θ))
            / (1 - 3 * U (u0 * sqrt (1 - 2 * u0) * sin θ)) - 1) ≤
        2 * (u0 * sqrt (1 - 2 * u0)) * (2 + deltaVar us) := by
  set β := u0 * sqrt (1 - 2 * u0) with hβ
  set c := 2 + deltaVar us with hc
  have hus0 : 0 < us := hu0.trans_le hus
  have hβpos : 0 < β := mul_pos hu0 (sqrt_pos.2 (by linarith))
  -- the constant `c = G(u_*)/(u_*·√(1 − 2u_*))`
  set σs := sqrt (1 - 2 * us) with hσs
  have hσs0 : 0 < σs := sqrt_pos.2 (by linarith)
  set R := (sqrt (1 - 2 * us) / (1 - 3 * us) - 1) / us with hR
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact div_nonneg (by linarith [l2v_G_ge hus0 hus3]) hus0.le
  have hcR : c = R / σs := by
    rw [hc, hR, deltaVar, div_div]
    ring
  have hc0 : 0 ≤ c := by rw [hcR]; exact div_nonneg hR0 hσs0.le
  -- `U` does not decrease on `(0, β)`
  have hUmono : MonotoneOn U (Ioo 0 β) := by
    intro w1 hw1 w2 hw2 hle
    by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨h1a, h1b⟩ := hU w1 hw1
    obtain ⟨h2a, h2b⟩ := hU w2 hw2
    have hph := l2v_phi_mono h2a.1.le hlt.le (by linarith [h1a.2])
    rw [h1b, h2b] at hph
    have hweq : w1 = w2 := le_antisymm hle hph
    rw [hweq] at hlt
    exact lt_irrefl _ hlt
  -- the pointwise bounds
  have key : ∀ θ ∈ Ioo 0 (π / 2),
      2 * (β * sin θ) ≤
          sqrt (1 - 2 * U (β * sin θ)) / (1 - 3 * U (β * sin θ)) - 1 ∧
        sqrt (1 - 2 * U (β * sin θ)) / (1 - 3 * U (β * sin θ)) - 1 ≤ c * (β * sin θ) := by
    intro θ hθ
    have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hs1 : sin θ < 1 := by
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, pi_pos]) le_rfl hθ.2
      rwa [sin_pi_div_two] at this
    have hw : β * sin θ ∈ Ioo 0 β :=
      ⟨mul_pos hβpos hs0, by nlinarith⟩
    obtain ⟨hu, huw⟩ := hU _ hw
    set u := U (β * sin θ) with hudef
    have hu3 : u < 1 / 3 := by linarith [hu.2]
    have hσu1 : sqrt (1 - 2 * u) ≤ 1 :=
      calc sqrt (1 - 2 * u) ≤ sqrt 1 := sqrt_le_sqrt (by linarith [hu.1])
        _ = 1 := sqrt_one
    constructor
    · -- `G(u) ≥ 2u ≥ 2w`
      have h1 := l2v_G_ge hu.1 hu3
      have h2 : β * sin θ ≤ u := by
        rw [← huw]
        nlinarith [hu.1]
      linarith
    · -- `G(u) ≤ u·R ≤ c·w`
      have hratio := l2v_ratio_mono hu.1 (hu.2.trans hus) hus3
      have hGu : sqrt (1 - 2 * u) / (1 - 3 * u) - 1 ≤ R * u := by
        have := mul_le_mul_of_nonneg_right hratio hu.1.le
        rwa [div_mul_cancel₀ _ hu.1.ne'] at this
      have hσ : u * σs ≤ β * sin θ := by
        rw [← huw]
        exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith [hu.2])) hu.1.le
      have hRu : R * u ≤ c * (β * sin θ) := by
        rw [hcR, div_mul_eq_mul_div R σs (β * sin θ), le_div_iff₀ hσs0]
        nlinarith [mul_le_mul_of_nonneg_left hσ hR0]
      linarith
  -- the integrand, its measurability and its bound
  set F : ℝ → ℝ := fun θ => sqrt (1 - 2 * U (β * sin θ)) / (1 - 3 * U (β * sin θ)) - 1 with hF
  have hVmono : MonotoneOn (fun θ => U (β * sin θ)) (Ioo 0 (π / 2)) := by
    intro θ1 h1 θ2 h2 hle
    have hs1 : 0 < sin θ1 := sin_pos_of_pos_of_lt_pi h1.1 (by linarith [h1.2, pi_pos])
    have hs2 : 0 < sin θ2 := sin_pos_of_pos_of_lt_pi h2.1 (by linarith [h2.2, pi_pos])
    have hle' : sin θ1 ≤ sin θ2 :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [h1.1, pi_pos]) h2.2.le hle
    have hlt2 : sin θ2 < 1 := by
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [h2.1, pi_pos]) le_rfl h2.2
      rwa [sin_pi_div_two] at this
    have hlt1 : sin θ1 < 1 := lt_of_le_of_lt hle' hlt2
    exact hUmono ⟨mul_pos hβpos hs1, by nlinarith⟩ ⟨mul_pos hβpos hs2, by nlinarith⟩
      (mul_le_mul_of_nonneg_left hle' hβpos.le)
  have hGmeas : Measurable (fun u : ℝ => sqrt (1 - 2 * u) / (1 - 3 * u) - 1) := by
    fun_prop
  have hFmeas : AEStronglyMeasurable F (volume.restrict (Ioo 0 (π / 2))) :=
    (hGmeas.comp_aemeasurable
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hVmono)).aestronglyMeasurable
  have hFint : IntegrableOn F (Ioo 0 (π / 2)) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top hFmeas (c * β) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun θ hθ => ?_)
    obtain ⟨hl, hr⟩ := key θ hθ
    have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hs1 : sin θ ≤ 1 := sin_le_one θ
    have hF0 : 0 ≤ F θ := by
      show 0 ≤ sqrt (1 - 2 * U (β * sin θ)) / (1 - 3 * U (β * sin θ)) - 1
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    show sqrt (1 - 2 * U (β * sin θ)) / (1 - 3 * U (β * sin θ)) - 1 ≤ c * β
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hβpos.le hs1) hc0]
  have hsinint : ∀ r : ℝ, IntegrableOn (fun θ => r * (β * sin θ)) (Ioo 0 (π / 2)) := by
    intro r
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hsinI : ∀ r : ℝ, ∫ θ in Ioo 0 (π / 2), r * (β * sin θ) = r * β := by
    intro r
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
    simp [cos_pi_div_two, cos_zero]
  have hII : ∫ θ in (0 : ℝ)..(π / 2), F θ = ∫ θ in Ioo 0 (π / 2), F θ := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  have hlow : ∫ θ in Ioo 0 (π / 2), 2 * (β * sin θ) ≤ ∫ θ in Ioo 0 (π / 2), F θ :=
    setIntegral_mono_on (hsinint 2) hFint measurableSet_Ioo (fun θ hθ => (key θ hθ).1)
  have hupp : ∫ θ in Ioo 0 (π / 2), F θ ≤ ∫ θ in Ioo 0 (π / 2), c * (β * sin θ) :=
    setIntegral_mono_on hFint (hsinint c) measurableSet_Ioo (fun θ hθ => (key θ hθ).2)
  rw [hsinI] at hlow hupp
  have hgoal : ∫ θ in (0 : ℝ)..(π / 2),
      (sqrt (1 - 2 * U (β * sin θ)) / (1 - 3 * U (β * sin θ)) - 1) =
        ∫ θ in Ioo 0 (π / 2), F θ := hII
  rw [hgoal]
  constructor <;> nlinarith

/-! ### The members -/

/-- A member of the class of `light_turn_enclosure_variable`: `u_* = u₀ = 1/10`, with `u(w)` from
the intermediate value theorem. -/
theorem light_turn_enclosure_variable_member :
    ∃ us u0 : ℝ, ∃ U : ℝ → ℝ, 0 < u0 ∧ u0 ≤ us ∧ us < 1 / 3 ∧
      ∀ w ∈ Ioo 0 (u0 * sqrt (1 - 2 * u0)), U w ∈ Ioc 0 u0 ∧ U w * sqrt (1 - 2 * U w) = w := by
  have hex : ∀ w : ℝ, ∃ u : ℝ, w ∈ Ioo 0 ((1 / 10 : ℝ) * sqrt (1 - 2 * (1 / 10))) →
      (u ∈ Ioc 0 (1 / 10 : ℝ) ∧ u * sqrt (1 - 2 * u) = w) := by
    intro w
    by_cases hw : w ∈ Ioo 0 ((1 / 10 : ℝ) * sqrt (1 - 2 * (1 / 10)))
    · have hcont : ContinuousOn (fun u : ℝ => u * sqrt (1 - 2 * u)) (Icc 0 (1 / 10)) := by
        fun_prop
      have hivt := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 10) hcont
      have h0 : (0 : ℝ) * sqrt (1 - 2 * 0) = 0 := by simp
      have hw' : w ∈ Ioo ((fun u : ℝ => u * sqrt (1 - 2 * u)) 0)
          ((fun u : ℝ => u * sqrt (1 - 2 * u)) (1 / 10)) := by
        show w ∈ Ioo ((0 : ℝ) * sqrt (1 - 2 * 0)) ((1 / 10 : ℝ) * sqrt (1 - 2 * (1 / 10)))
        rw [h0]
        exact hw
      obtain ⟨u, hu, hfu⟩ := hivt hw'
      exact ⟨u, fun _ => ⟨⟨hu.1, hu.2.le⟩, hfu⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose U hU using hex
  exact ⟨1 / 10, 1 / 10, U, by norm_num, le_rfl, by norm_num, fun w hw => hU w hw⟩

/-- A member of the class of `orbit_turn_divided_difference`: `E(u) = u²`, `A = 1`, `B = 0`,
`a = 1`, `p = 2`. -/
theorem orbit_turn_divided_difference_member :
    ∃ (E : ℝ → ℝ) (A B a p : ℝ), a < p ∧ a + p ≠ 0 ∧ A * E a - B - a ^ 2 = 0 ∧
      A * E p - B - p ^ 2 = 0 :=
  ⟨fun u => u ^ 2, 1, 0, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- A member of the class of `orbit_turn_rulers_on_orbit` (its hypotheses ask nothing of `Y'` and
`E`): `Y = 1`, `c = 1`,
`a = 1/100`, `p = 1/50`. -/
theorem orbit_turn_rulers_on_orbit_member :
    ∃ (Y : ℝ → ℝ) (c a p : ℝ), c ≠ 0 ∧ a ≤ p ∧
      IntervalIntegrable (fun t => 1 / Y t) volume 0 a ∧
      IntervalIntegrable (fun t => 1 / Y t) volume a p :=
  ⟨fun _ => 1, 1, 1 / 100, 1 / 50, one_ne_zero, by norm_num,
    by simp, by simp⟩

end L2V3

/-! ## Part RMA -/

section RMA

open intervalIntegral

/-- A step (mathematics): on `[a, p]` the rulers of the class are at least `y_m`: `u²k(u) ≥ −Ku²`,
and `1 − γ₁u − Ku²` lies above the chord between its values at `a` and `p`. -/
lemma rmA_Y_ge {g K a p : ℝ} {k : ℝ → ℝ} (hap : a < p) (hK : 0 ≤ K)
    (hkK : ∀ u ∈ Icc a p, |k u| ≤ K) {u : ℝ} (hu : u ∈ Icc a p) :
    rmYm g K a p ≤ rulersY g k u := by
  have h1 : -K ≤ k u := by
    have := hkK u hu
    have := neg_abs_le (k u)
    linarith
  have h2 : u ^ 2 * (-K) ≤ u ^ 2 * k u := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
  have hm1 : rmYm g K a p ≤ 1 - g * a - K * a ^ 2 := min_le_left _ _
  have hm2 : rmYm g K a p ≤ 1 - g * p - K * p ^ 2 := min_le_right _ _
  have hpu : 0 ≤ p - u := sub_nonneg.2 hu.2
  have hua : 0 ≤ u - a := sub_nonneg.2 hu.1
  have hpa : 0 < p - a := sub_pos.2 hap
  have key : (p - a) * rmYm g K a p ≤ (p - a) * (1 - g * u - K * u ^ 2) := by
    have e : (p - a) * (1 - g * u - K * u ^ 2) = (p - u) * (1 - g * a - K * a ^ 2)
        + (u - a) * (1 - g * p - K * p ^ 2) + K * (p - u) * (u - a) * (p - a) := by ring
    rw [e]
    have i1 := mul_le_mul_of_nonneg_left hm1 hpu
    have i2 := mul_le_mul_of_nonneg_left hm2 hua
    have i3 : 0 ≤ K * (p - u) * (u - a) * (p - a) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK hpu) hua) hpa.le
    nlinarith
  have := le_of_mul_le_mul_left key hpa
  unfold rulersY
  nlinarith

/-- A step (mathematics): on `[a, p]`, `1 − γ₁u ≥ y₀m` (a linear function lies above the smaller
of its values at the ends). -/
lemma rmA_Y0_ge {g a p : ℝ} (hap : a < p) {u : ℝ} (hu : u ∈ Icc a p) :
    rmY0m g a p ≤ 1 - g * u := by
  have hm1 : rmY0m g a p ≤ 1 - g * a := min_le_left _ _
  have hm2 : rmY0m g a p ≤ 1 - g * p := min_le_right _ _
  have hpu : 0 ≤ p - u := sub_nonneg.2 hu.2
  have hua : 0 ≤ u - a := sub_nonneg.2 hu.1
  have hpa : 0 < p - a := sub_pos.2 hap
  have key : (p - a) * rmY0m g a p ≤ (p - a) * (1 - g * u) := by
    have e : (p - a) * (1 - g * u) = (p - u) * (1 - g * a) + (u - a) * (1 - g * p) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hm1 hpu, mul_le_mul_of_nonneg_left hm2 hua]
  exact le_of_mul_le_mul_left key hpa

/-- A step (mathematics): the rulers of the class are measurable when `k` is. -/
lemma rmA_measurable_Y {g : ℝ} {k : ℝ → ℝ} (hk : Measurable k) : Measurable (rulersY g k) := by
  have e : rulersY g k = fun u => 1 - g * u + u ^ 2 * k u := rfl
  rw [e]
  fun_prop

/-- A step (mathematics): `1/Z` is interval integrable on `[a, p]` when `Z` is measurable and at
least `m > 0` there. -/
lemma rmA_intervalIntegrable_inv {Z : ℝ → ℝ} (hZ : Measurable Z) {a p m : ℝ} (hap : a ≤ p)
    (hm : 0 < m) (hZm : ∀ u ∈ Icc a p, m ≤ Z u) :
    IntervalIntegrable (fun t => 1 / Z t) volume a p := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hap]
  refine Measure.integrableOn_of_bounded (M := 1 / m) measure_Icc_lt_top.ne
    (measurable_const.div hZ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
  have hZt := hZm t ht
  have hpos : 0 < Z t := lt_of_lt_of_le hm hZt
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hpos)]
  exact one_div_le_one_div_of_le hm hZt

/-- A step (mathematics): `Ẽ = exp(2∫ₐᵘ 1/Z)` is absolutely continuous on `[a, p]` when `1/Z` is
interval integrable there (the primitive is absolutely continuous, and `x ↦ e^(2x)` is Lipschitz on
the compact set of its values). -/
lemma rmA_orbitE_ac {Z : ℝ → ℝ} {a p : ℝ}
    (hint : IntervalIntegrable (fun t => 1 / Z t) volume a p) :
    AbsolutelyContinuousOnInterval (orbitE Z a) a p := by
  have hΛ : AbsolutelyContinuousOnInterval (fun u => ∫ t in a..u, 1 / Z t) a p :=
    hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hΛ.continuousOn
  have hexp : ContDiffOn ℝ 1 (fun x : ℝ => exp (2 * x)) (Icc (-C) C) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  obtain ⟨L, hL⟩ := hexp.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo (fun u => ∫ t in a..u, 1 / Z t) (uIcc a p) (Icc (-C) C) := by
    intro x hx
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    exact abs_le.1 this
  exact hL.comp_absolutelyContinuousOnInterval hmaps hΛ

/-- A step (mathematics): `Ẽ` has, at almost every place of `[a, p]`, the derivative `Ẽ·2/Z`
(Lebesgue's differentiation theorem for the primitive, and the derivative of a
composition). -/
lemma rmA_orbitE_ae_hasDerivAt {Z : ℝ → ℝ} {a p : ℝ}
    (hint : IntervalIntegrable (fun t => 1 / Z t) volume a p) :
    ∀ᵐ t, t ∈ uIcc a p → HasDerivAt (orbitE Z a) (orbitE Z a t * (2 * (1 / Z t))) t := by
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht htmem
  have h := ht htmem a left_mem_uIcc
  exact (h.const_mul 2).exp

/-- A step (mathematics): `|eˣ − 1| ≤ e^|x| − 1`. -/
lemma rmA_abs_exp_sub_one (x : ℝ) : |exp x - 1| ≤ exp |x| - 1 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  · have hlt : exp x - 1 < 0 := by linarith [Real.exp_lt_one_iff.2 hx]
    rw [abs_of_neg hx, abs_of_neg hlt]
    have h1 := Real.add_one_le_exp x
    have h2 := Real.add_one_le_exp (-x)
    linarith

/-- A step (mathematics): `|1/Y − 1/Y₀| = u²|k|/(Y·Y₀) ≤ K u²/(y_m·y₀m)` on `[a, p]`. -/
lemma rmA_inv_sub_le {g K a p : ℝ} {k : ℝ → ℝ} (hap : a < p) (hK : 0 ≤ K)
    (hkK : ∀ u ∈ Icc a p, |k u| ≤ K) (hym : 0 < rmYm g K a p) (hy0m : 0 < rmY0m g a p)
    {u : ℝ} (hu : u ∈ Icc a p) :
    |1 / rulersY g k u - 1 / (1 - g * u)| ≤ K * u ^ 2 / (rmYm g K a p * rmY0m g a p) := by
  have hY := rmA_Y_ge (g := g) hap hK hkK hu
  have hY0 := rmA_Y0_ge (g := g) hap hu
  have hYp : 0 < rulersY g k u := lt_of_lt_of_le hym hY
  have hY0p : 0 < 1 - g * u := lt_of_lt_of_le hy0m hY0
  have e : 1 / rulersY g k u - 1 / (1 - g * u)
      = -(u ^ 2 * k u) / (rulersY g k u * (1 - g * u)) := by
    rw [div_sub_div _ _ hYp.ne' hY0p.ne']
    congr 1
    unfold rulersY
    ring
  rw [e, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos (mul_pos hYp hY0p)]
  have hk := hkK u hu
  have hden : rmYm g K a p * rmY0m g a p ≤ rulersY g k u * (1 - g * u) :=
    mul_le_mul hY hY0 hy0m.le hYp.le
  calc u ^ 2 * |k u| / (rulersY g k u * (1 - g * u))
      ≤ u ^ 2 * K / (rulersY g k u * (1 - g * u)) := by
        apply div_le_div_of_nonneg_right ?_ (mul_pos hYp hY0p).le
        exact mul_le_mul_of_nonneg_left hk (sq_nonneg u)
    _ ≤ u ^ 2 * K / (rmYm g K a p * rmY0m g a p) :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg u) hK) (mul_pos hym hy0m) hden
    _ = K * u ^ 2 / (rmYm g K a p * rmY0m g a p) := by ring

/-- A step (mathematics): `|Λ̃(u) − Λ̃₀(u)| ≤ ∫ₐᵖ K t²/(y_m y₀m) dt = ℓ` on `[a, p]`. -/
lemma rmA_lam_diff_le {g K a p : ℝ} {k : ℝ → ℝ} (hap : a < p) (hK : 0 ≤ K)
    (hk : Measurable k) (hkK : ∀ u ∈ Icc a p, |k u| ≤ K) (hym : 0 < rmYm g K a p)
    (hy0m : 0 < rmY0m g a p) {u : ℝ} (hu : u ∈ Icc a p) :
    |(∫ t in a..u, 1 / rulersY g k t) - ∫ t in a..u, 1 / (1 - g * t)| ≤ rmEll g K a p := by
  have hsub : uIcc a u ⊆ uIcc a p := by
    rw [uIcc_of_le hu.1, uIcc_of_le hap.le]
    exact Icc_subset_Icc le_rfl hu.2
  have hiY : IntervalIntegrable (fun t => 1 / rulersY g k t) volume a u :=
    (rmA_intervalIntegrable_inv (rmA_measurable_Y hk) hap.le hym
      (fun v hv => rmA_Y_ge hap hK hkK hv)).mono_set hsub
  have hiY0 : IntervalIntegrable (fun t => 1 / (1 - g * t)) volume a u :=
    (rmA_intervalIntegrable_inv (Z := fun t => 1 - g * t)
      (measurable_const.sub (measurable_const.mul measurable_id)) hap.le hy0m
      (fun v hv => rmA_Y0_ge hap hv)).mono_set hsub
  rw [← integral_sub hiY hiY0]
  have hc : 0 ≤ K / (rmYm g K a p * rmY0m g a p) := div_nonneg hK (mul_pos hym hy0m).le
  have hcont : Continuous (fun t : ℝ => K / (rmYm g K a p * rmY0m g a p) * t ^ 2) := by
    fun_prop
  calc |∫ t in a..u, (1 / rulersY g k t - 1 / (1 - g * t))|
      ≤ ∫ t in a..u, |1 / rulersY g k t - 1 / (1 - g * t)| := abs_integral_le_integral_abs hu.1
    _ ≤ ∫ t in a..u, K / (rmYm g K a p * rmY0m g a p) * t ^ 2 := by
        apply integral_mono_on hu.1 (hiY.sub hiY0).abs (hcont.intervalIntegrable _ _)
        intro t ht
        have h := rmA_inv_sub_le hap hK hkK hym hy0m ⟨ht.1, ht.2.trans hu.2⟩
        calc |1 / rulersY g k t - 1 / (1 - g * t)|
            ≤ K * t ^ 2 / (rmYm g K a p * rmY0m g a p) := h
          _ = K / (rmYm g K a p * rmY0m g a p) * t ^ 2 := by ring
    _ ≤ ∫ t in a..p, K / (rmYm g K a p * rmY0m g a p) * t ^ 2 := by
        apply integral_mono_interval le_rfl hu.1 hu.2
        · exact Eventually.of_forall (fun t => mul_nonneg hc (sq_nonneg t))
        · exact hcont.intervalIntegrable _ _
    _ = rmEll g K a p := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        unfold rmEll
        field_simp
        ring

/-- A step (mathematics): on `[a, p]`, `1 ≤ Ẽ₀ ≤ Ẽ₀(p)` (the integrand `1/Y₀` is positive). -/
lemma rmA_E0_le {g a p : ℝ} (hap : a < p) (hy0m : 0 < rmY0m g a p) {u : ℝ} (hu : u ∈ Icc a p) :
    1 ≤ orbitE (fun u => 1 - g * u) a u ∧ orbitE (fun u => 1 - g * u) a u ≤ rmE0p g a p := by
  have hpos : ∀ s ∈ Icc a p, 0 < 1 - g * s := fun s hs => lt_of_lt_of_le hy0m (rmA_Y0_ge hap hs)
  have hiY0 : IntervalIntegrable (fun t => 1 / (1 - g * t)) volume a p :=
    rmA_intervalIntegrable_inv (Z := fun t => 1 - g * t)
      (measurable_const.sub (measurable_const.mul measurable_id)) hap.le hy0m
      (fun v hv => rmA_Y0_ge hap hv)
  have h0 : 0 ≤ ∫ t in a..u, 1 / (1 - g * t) :=
    integral_nonneg hu.1 (fun t ht => (one_div_pos.2 (hpos t ⟨ht.1, ht.2.trans hu.2⟩)).le)
  have h1 : (∫ t in a..u, 1 / (1 - g * t)) ≤ ∫ t in a..p, 1 / (1 - g * t) := by
    apply integral_mono_interval le_rfl hu.1 hu.2 ?_ hiY0
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    exact (one_div_pos.2 (hpos t ⟨ht.1.le, ht.2⟩)).le
  unfold rmE0p orbitE
  simp only
  constructor
  · exact Real.one_le_exp (by linarith)
  · exact Real.exp_le_exp.2 (by linarith)

/-- A step (mathematics): at every place of `[a, p]`,
`|Ẽ·2/Y − Ẽ₀·2/Y₀| ≤ 2Ẽ|1/Y − 1/Y₀| + 2|Ẽ − Ẽ₀|/Y₀ ≤ D̄`, with `Ẽ ≤ Ẽ₀(p)e^(2ℓ)` and
`|Ẽ − Ẽ₀| ≤ Ẽ₀(p)(e^(2ℓ) − 1)`. -/
lemma rmA_D_le {g K a p : ℝ} {k : ℝ → ℝ} (ha : 0 < a) (hap : a < p) (hK : 0 ≤ K)
    (hk : Measurable k) (hkK : ∀ u ∈ Icc a p, |k u| ≤ K) (hym : 0 < rmYm g K a p)
    (hy0m : 0 < rmY0m g a p) {t : ℝ} (ht : t ∈ Icc a p) :
    |orbitE (rulersY g k) a t * (2 * (1 / rulersY g k t))
        - orbitE (fun u => 1 - g * u) a t * (2 * (1 / (1 - g * t)))| ≤ rmDbar g K a p := by
  have hd := rmA_lam_diff_le hap hK hk hkK hym hy0m ht
  have hE0 := rmA_E0_le hap hy0m ht
  set d := (∫ s in a..t, 1 / rulersY g k s) - ∫ s in a..t, 1 / (1 - g * s) with hd_def
  set ℓ := rmEll g K a p with hℓ
  set E0p := rmE0p g a p with hE0p
  have hE : orbitE (rulersY g k) a t = orbitE (fun u => 1 - g * u) a t * exp (2 * d) := by
    unfold orbitE
    simp only
    rw [← Real.exp_add]
    congr 1
    rw [hd_def]
    ring
  set E := orbitE (rulersY g k) a t with hE_def
  set E0 := orbitE (fun u => 1 - g * u) a t with hE0_def
  have hEnn : 0 ≤ E := by rw [hE_def]; unfold orbitE; exact (exp_pos _).le
  have hE0p1 : 1 ≤ E0p := le_trans hE0.1 hE0.2
  have hd2 : |2 * d| ≤ 2 * ℓ := by rw [abs_mul, abs_two]; linarith
  have hexp : exp (2 * d) ≤ exp (2 * ℓ) := Real.exp_le_exp.2 (le_trans (le_abs_self _) hd2)
  have hEle : E ≤ E0p * exp (2 * ℓ) := by
    rw [hE]
    exact mul_le_mul hE0.2 hexp (exp_pos _).le (by linarith)
  have hEdiff : |E - E0| ≤ E0p * (exp (2 * ℓ) - 1) := by
    have e : E - E0 = E0 * (exp (2 * d) - 1) := by rw [hE]; ring
    rw [e, abs_mul, abs_of_nonneg (by linarith [hE0.1])]
    have h1 := rmA_abs_exp_sub_one (2 * d)
    have h2 : exp |2 * d| ≤ exp (2 * ℓ) := Real.exp_le_exp.2 hd2
    have h3 : 0 ≤ |exp (2 * d) - 1| := abs_nonneg _
    have h4 : |exp (2 * d) - 1| ≤ exp (2 * ℓ) - 1 := by linarith
    exact mul_le_mul hE0.2 h4 h3 (by linarith)
  have hY0 := rmA_Y0_ge (g := g) hap ht
  have hY0p : 0 < 1 - g * t := lt_of_lt_of_le hy0m hY0
  have hA0pos : 0 < 1 / (1 - g * t) := one_div_pos.2 hY0p
  have hA0le : 1 / (1 - g * t) ≤ 1 / rmY0m g a p := one_div_le_one_div_of_le hy0m hY0
  have hA : |1 / rulersY g k t - 1 / (1 - g * t)| ≤ K * p ^ 2 / (rmYm g K a p * rmY0m g a p) := by
    have h := rmA_inv_sub_le hap hK hkK hym hy0m ht
    have htp : t ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (ha.le.trans ht.1) ht.2 2
    have : K * t ^ 2 / (rmYm g K a p * rmY0m g a p) ≤ K * p ^ 2 / (rmYm g K a p * rmY0m g a p) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htp hK) (mul_pos hym hy0m).le
    linarith
  have hKp : 0 ≤ K * p ^ 2 / (rmYm g K a p * rmY0m g a p) :=
    div_nonneg (mul_nonneg hK (sq_nonneg p)) (mul_pos hym hy0m).le
  have e : E * (2 * (1 / rulersY g k t)) - E0 * (2 * (1 / (1 - g * t)))
      = 2 * E * (1 / rulersY g k t - 1 / (1 - g * t)) + 2 * (E - E0) * (1 / (1 - g * t)) := by
    ring
  rw [e]
  have i1 : |2 * E * (1 / rulersY g k t - 1 / (1 - g * t))|
      ≤ 2 * (E0p * exp (2 * ℓ)) * (K * p ^ 2 / (rmYm g K a p * rmY0m g a p)) := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hEnn]
    have := mul_le_mul hEle hA (abs_nonneg _) (by positivity)
    nlinarith
  have i2 : |2 * (E - E0) * (1 / (1 - g * t))|
      ≤ 2 * (E0p * (exp (2 * ℓ) - 1)) * (1 / rmY0m g a p) := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hA0pos]
    have := mul_le_mul hEdiff hA0le hA0pos.le (by nlinarith [abs_nonneg (E - E0)])
    nlinarith
  calc |2 * E * (1 / rulersY g k t - 1 / (1 - g * t)) + 2 * (E - E0) * (1 / (1 - g * t))|
      ≤ |2 * E * (1 / rulersY g k t - 1 / (1 - g * t))| + |2 * (E - E0) * (1 / (1 - g * t))| :=
        abs_add_le _ _
    _ ≤ 2 * (E0p * exp (2 * ℓ)) * (K * p ^ 2 / (rmYm g K a p * rmY0m g a p))
        + 2 * (E0p * (exp (2 * ℓ) - 1)) * (1 / rmY0m g a p) := add_le_add i1 i2
    _ = rmDbar g K a p := by
        rw [hℓ, hE0p]
        unfold rmDbar
        ring

/-- A step (mathematics): `Δ = Ẽ − Ẽ₀` is `D̄`-Lipschitz on `[a, p]` (it is absolutely continuous,
its derivative is `Ẽ·2/Y − Ẽ₀·2/Y₀` almost everywhere, at most `D̄` there, and the fundamental theorem
of calculus holds for absolutely continuous functions). -/
lemma rmA_delta_lip {g K a p : ℝ} {k : ℝ → ℝ} (ha : 0 < a) (hap : a < p) (hK : 0 ≤ K)
    (hk : Measurable k) (hkK : ∀ u ∈ Icc a p, |k u| ≤ K) (hym : 0 < rmYm g K a p)
    (hy0m : 0 < rmY0m g a p) {x y : ℝ} (hx : x ∈ Icc a p) (hy : y ∈ Icc a p) (hxy : x ≤ y) :
    |(orbitE (rulersY g k) a y - orbitE (fun u => 1 - g * u) a y)
      - (orbitE (rulersY g k) a x - orbitE (fun u => 1 - g * u) a x)|
        ≤ rmDbar g K a p * (y - x) := by
  have hiY : IntervalIntegrable (fun t => 1 / rulersY g k t) volume a p :=
    rmA_intervalIntegrable_inv (rmA_measurable_Y hk) hap.le hym (fun v hv => rmA_Y_ge hap hK hkK hv)
  have hiY0 : IntervalIntegrable (fun t => 1 / (fun u => 1 - g * u) t) volume a p :=
    rmA_intervalIntegrable_inv (Z := fun u => 1 - g * u)
      (measurable_const.sub (measurable_const.mul measurable_id)) hap.le hy0m
      (fun v hv => rmA_Y0_ge hap hv)
  have hac : AbsolutelyContinuousOnInterval
      (fun t => orbitE (rulersY g k) a t - orbitE (fun u => 1 - g * u) a t) a p :=
    (rmA_orbitE_ac hiY).sub (rmA_orbitE_ac hiY0)
  have hsub : uIcc x y ⊆ uIcc a p := by
    rw [uIcc_of_le hxy, uIcc_of_le hap.le]
    exact Icc_subset_Icc hx.1 hy.2
  have hac' := hac.mono hsub
  have hF := hac'.integral_deriv_eq_sub
  beta_reduce at hF
  rw [← hF]
  have hb := norm_integral_le_of_norm_le_const_ae (a := x) (b := y) (C := rmDbar g K a p)
    (f := deriv (fun t => orbitE (rulersY g k) a t - orbitE (fun u => 1 - g * u) a t)) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at hb
    exact hb
  filter_upwards [rmA_orbitE_ae_hasDerivAt hiY, rmA_orbitE_ae_hasDerivAt hiY0] with t h1 h2 htI
  have htI' : t ∈ Icc a p := by
    rw [uIoc_of_le hxy] at htI
    exact ⟨hx.1.trans htI.1.le, htI.2.trans hy.2⟩
  have htu : t ∈ uIcc a p := by rw [uIcc_of_le hap.le]; exact htI'
  have hd : HasDerivAt (fun t => orbitE (rulersY g k) a t - orbitE (fun u => 1 - g * u) a t) _ t :=
    (h1 htu).sub (h2 htu)
  rw [hd.deriv, Real.norm_eq_abs]
  exact rmA_D_le ha hap hK hk hkK hym hy0m htI'

/-- A step (mathematics): if `2m ≤ F'' ≤ 2M` on `(a, p)` and `F` is continuous on `[a, p]`, then
`m ≤ F[a, p, u] ≤ M` for `u` in `(a, p)` (`F − m t²` is convex, `F − M t²` concave). -/
lemma rmA_dd2_of_deriv2 {F F' F'' : ℝ → ℝ} {a p m M : ℝ} (hap : a < p)
    (hF : ContinuousOn F (Icc a p)) (hF' : ∀ x ∈ Ioo a p, HasDerivAt F (F' x) x)
    (hF'' : ∀ x ∈ Ioo a p, HasDerivAt F' (F'' x) x)
    (hm : ∀ x ∈ Ioo a p, 2 * m ≤ F'' x) (hM : ∀ x ∈ Ioo a p, F'' x ≤ 2 * M)
    {u : ℝ} (hu : u ∈ Ioo a p) : m ≤ dd2 F a p u ∧ dd2 F a p u ≤ M := by
  have hint : interior (Icc a p) = Ioo a p := interior_Icc
  have hpa : 0 < p - a := sub_pos.2 hap
  have hua : u - a ≠ 0 := (sub_pos.2 hu.1).ne'
  have hpu : p - u ≠ 0 := (sub_pos.2 hu.2).ne'
  have hmemA : a ∈ Icc a p := ⟨le_rfl, hap.le⟩
  have hmemP : p ∈ Icc a p := ⟨hap.le, le_rfl⟩
  -- the slopes of `F − c t²`
  have slope_eq : ∀ c x y : ℝ, y - x ≠ 0 →
      ((F y - c * (y * y)) - (F x - c * (x * x))) / (y - x) = dd1 F x y - c * (x + y) := by
    intro c x y hxy
    unfold dd1
    field_simp
    ring
  have hdd2 : dd2 F a p u = (dd1 F u p - dd1 F a u) / (p - a) := rfl
  constructor
  · have hconv : ConvexOn ℝ (Icc a p) (fun t => F t - m * (t * t)) := by
      apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a p)
        (f' := fun t => F' t - m * (2 * t)) (f'' := fun t => F'' t - 2 * m)
      · exact hF.sub (continuousOn_const.mul (continuousOn_id.mul continuousOn_id))
      · intro x hx
        rw [hint] at hx ⊢
        have h := (hF' x hx).sub (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul m)
        exact (h.congr_deriv (by ring)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx ⊢
        have h := (hF'' x hx).sub (((hasDerivAt_id' x).const_mul 2).const_mul m)
        exact (h.congr_deriv (by ring)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have := hm x hx
        show 0 ≤ F'' x - 2 * m
        linarith
    have hs := hconv.slope_mono_adjacent hmemA hmemP hu.1 hu.2
    rw [slope_eq m a u hua, slope_eq m u p hpu] at hs
    rw [hdd2, le_div_iff₀ hpa]
    nlinarith
  · have hconc : ConcaveOn ℝ (Icc a p) (fun t => F t - M * (t * t)) := by
      apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a p)
        (f' := fun t => F' t - M * (2 * t)) (f'' := fun t => F'' t - 2 * M)
      · exact hF.sub (continuousOn_const.mul (continuousOn_id.mul continuousOn_id))
      · intro x hx
        rw [hint] at hx ⊢
        have h := (hF' x hx).sub (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul M)
        exact (h.congr_deriv (by ring)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx ⊢
        have h := (hF'' x hx).sub (((hasDerivAt_id' x).const_mul 2).const_mul M)
        exact (h.congr_deriv (by ring)).hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have := hM x hx
        show F'' x - 2 * M ≤ 0
        linarith
    have hs := hconc.slope_anti_adjacent hmemA hmemP hu.1 hu.2
    rw [slope_eq M a u hua, slope_eq M u p hpu] at hs
    rw [hdd2, div_le_iff₀ hpa]
    nlinarith

/-- A step (mathematics): `Ẽ₀` has the derivative `Ẽ₀·2/Y₀` at every place of `[a, p]` (the
fundamental theorem of calculus with the continuous integrand `1/Y₀`). -/
lemma rmA_E0_hasDerivAt {g a p : ℝ} (hap : a < p) (hy0m : 0 < rmY0m g a p) {t : ℝ}
    (ht : t ∈ Icc a p) :
    HasDerivAt (orbitE (fun u => 1 - g * u) a)
      (orbitE (fun u => 1 - g * u) a t * (2 * (1 / (1 - g * t)))) t := by
  have hpos : ∀ s ∈ Icc a p, 0 < 1 - g * s := fun s hs => lt_of_lt_of_le hy0m (rmA_Y0_ge hap hs)
  have hc1 : Continuous (fun s : ℝ => 1 - g * s) := by fun_prop
  have hcont : ContinuousOn (fun s : ℝ => 1 / (1 - g * s)) {s | 1 - g * s ≠ 0} :=
    fun s hs => (continuousAt_const.div hc1.continuousAt hs).continuousWithinAt
  have hopen : IsOpen {s : ℝ | 1 - g * s ≠ 0} := isOpen_ne_fun hc1 continuous_const
  have htne : 1 - g * t ≠ 0 := (hpos t ht).ne'
  have hint : IntervalIntegrable (fun s => 1 / (1 - g * s)) volume a t := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact (hpos s ⟨hs.1, hs.2.trans ht.2⟩).ne'
  have hderiv := integral_hasDerivAt_right hint (hcont.stronglyMeasurableAtFilter hopen t htne)
    (hcont.continuousAt (hopen.mem_nhds htne))
  exact (hderiv.const_mul 2).exp

/-- A step (mathematics): `0 < Ẽ₀[a, p, u] ≤ E₂` on `(a, p)`: `Ẽ₀'' = 2(2 + γ₁)Ẽ₀/Y₀²`, and
`Ẽ₀/Y₀²` increases on `[a, p]` (its derivative is `2(1 + γ₁)Ẽ₀/Y₀³ ≥ 0`), so
`2(2 + γ₁)/Y₀(a)² ≤ Ẽ₀'' ≤ 2E₂` there. -/
lemma rmA_dd2_E0 {g a p : ℝ} (hap : a < p) (hg : -1 < g) (hy0m : 0 < rmY0m g a p) {u : ℝ}
    (hu : u ∈ Ioo a p) :
    0 < dd2 (orbitE (fun u => 1 - g * u) a) a p u ∧
      dd2 (orbitE (fun u => 1 - g * u) a) a p u ≤ rmE2 g a p := by
  set E0 := orbitE (fun u => 1 - g * u) a with hE0
  have hpos : ∀ s ∈ Icc a p, 0 < 1 - g * s := fun s hs => lt_of_lt_of_le hy0m (rmA_Y0_ge hap hs)
  have hD : ∀ s ∈ Icc a p, HasDerivAt E0 (E0 s * (2 * (1 / (1 - g * s)))) s :=
    fun s hs => rmA_E0_hasDerivAt hap hy0m hs
  have hE0pos : ∀ s, 0 < E0 s := fun s => by rw [hE0]; unfold orbitE; exact exp_pos _
  have hcont : ContinuousOn E0 (Icc a p) := fun s hs => (hD s hs).continuousAt.continuousWithinAt
  -- the derivative of `2/Y₀`
  have hinv : ∀ s ∈ Icc a p, HasDerivAt (fun x => 2 * (1 / (1 - g * x)))
      (2 * (g / (1 - g * s) ^ 2)) s := by
    intro s hs
    have hne := (hpos s hs).ne'
    have h := (hasDerivAt_const s (1 : ℝ)).div
      (((hasDerivAt_id' s).const_mul g).const_sub 1) hne
    have h2 := h.const_mul 2
    exact h2.congr_deriv (by field_simp; ring)
  -- `Ẽ₀''`
  have hD2 : ∀ s ∈ Ioo a p, HasDerivAt (fun x => E0 x * (2 * (1 / (1 - g * x))))
      (2 * (2 + g) * E0 s / (1 - g * s) ^ 2) s := by
    intro s hs
    have hs' : s ∈ Icc a p := ⟨hs.1.le, hs.2.le⟩
    have hne := (hpos s hs').ne'
    have h := (hD s hs').mul (hinv s hs')
    exact h.congr_deriv (by field_simp)
  -- `r = Ẽ₀/Y₀²` increases on `[a, p]`
  have hr : MonotoneOn (fun x => E0 x / (1 - g * x) ^ 2) (Icc a p) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a p)
      (f' := fun x => 2 * (1 + g) * E0 x / (1 - g * x) ^ 3)
    · intro s hs
      exact ((hcont s hs).div (by fun_prop) (pow_pos (hpos s hs) 2).ne')
    · intro s hs
      rw [interior_Icc] at hs ⊢
      have hs' : s ∈ Icc a p := ⟨hs.1.le, hs.2.le⟩
      have hne := (hpos s hs').ne'
      have hsq : HasDerivAt (fun x => (1 - g * x) ^ 2) (2 * (1 - g * s) * (-g)) s := by
        have := (((hasDerivAt_id' s).const_mul g).const_sub 1).pow 2
        exact this.congr_deriv (by simp)
      have h := (hD s hs').div hsq (pow_pos (hpos s hs') 2).ne'
      exact (h.congr_deriv (by field_simp; ring)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc a p := ⟨hs.1.le, hs.2.le⟩
      have h1 : 0 < 1 + g := by linarith
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two h1.le) (hE0pos s).le)
        (pow_pos (hpos s hs') 3).le
  have hmemA : a ∈ Icc a p := ⟨le_rfl, hap.le⟩
  have hmemP : p ∈ Icc a p := ⟨hap.le, le_rfl⟩
  have h2g : 0 < 2 + g := by linarith
  have hb := rmA_dd2_of_deriv2 (F := E0) (F' := fun x => E0 x * (2 * (1 / (1 - g * x))))
    (F'' := fun s => 2 * (2 + g) * E0 s / (1 - g * s) ^ 2)
    (m := (2 + g) * (E0 a / (1 - g * a) ^ 2)) (M := rmE2 g a p) hap hcont
    (fun s hs => hD s ⟨hs.1.le, hs.2.le⟩) hD2
    (by
      intro s hs
      have := hr hmemA ⟨hs.1.le, hs.2.le⟩ hs.1.le
      simp only at this ⊢
      have e : 2 * (2 + g) * E0 s / (1 - g * s) ^ 2 = 2 * (2 + g) * (E0 s / (1 - g * s) ^ 2) := by
        ring
      rw [e]
      nlinarith)
    (by
      intro s hs
      have := hr ⟨hs.1.le, hs.2.le⟩ hmemP hs.2.le
      simp only at this ⊢
      have e : 2 * (2 + g) * E0 s / (1 - g * s) ^ 2 = 2 * (2 + g) * (E0 s / (1 - g * s) ^ 2) := by
        ring
      have e2 : rmE2 g a p = (2 + g) * (E0 p / (1 - g * p) ^ 2) := by
        unfold rmE2 rmE0p
        rw [hE0]
        ring
      rw [e, e2]
      nlinarith)
    hu
  refine ⟨lt_of_lt_of_le ?_ hb.1, hb.2⟩
  exact mul_pos h2g (div_pos (hE0pos a) (pow_pos (hpos a hmemA) 2))

/-- **A step of L3 (iii): the divided differences of `Ẽ`, bounded** (`RULERS_ALL.md`, R2 (iii),
steps 2 to 4).

For every `γ₁ > −1`, `K ≥ 0`, `0 < a < p`, every measurable `k` with `|k| ≤ K` on `[a, p]`, with
`y_m > 0` and `y₀m > 0`, and with `Ẽ`, `Ẽ₀` normalized at `a` for `Y = 1 − γ₁u + u²k(u)` and the family
member `Y₀ = 1 − γ₁u`: `Ẽ₀[a, p] = E₁`; `|Ẽ[a, p] − E₁| ≤ D̄`; and for every `u ∈ (a, p)`,
`|Ẽ[a, p, u] − Ẽ₀[a, p, u]| ≤ 2D̄/(p − a)` and `0 < Ẽ₀[a, p, u] ≤ E₂`. Of `k` only its measurability
and its bound are used: `Ẽ − Ẽ₀` is absolutely continuous on `[a, p]` with a derivative `D`, `|D| ≤ D̄`,
almost everywhere (the fundamental theorem of calculus for absolutely continuous functions).
Mathematics. Gate: G3 GENERAL; G4 pass (there is no difference between inside and outside L); G7
needed by `orbit_turn_remainder_bound`; G8 a step. -/
theorem orbitE_divided_difference_bounds (g K a p : ℝ) (k : ℝ → ℝ) (ha : 0 < a) (hap : a < p)
    (hg : -1 < g) (hK : 0 ≤ K) (hk : Measurable k) (hkK : ∀ u ∈ Icc a p, |k u| ≤ K)
    (hym : 0 < rmYm g K a p) (hy0m : 0 < rmY0m g a p) :
    dd1 (orbitE (fun u => 1 - g * u) a) a p = rmE1 g a p ∧
    |dd1 (orbitE (rulersY g k) a) a p - rmE1 g a p| ≤ rmDbar g K a p ∧
    ∀ u ∈ Ioo a p,
      |dd2 (orbitE (rulersY g k) a) a p u - dd2 (orbitE (fun u => 1 - g * u) a) a p u|
          ≤ 2 * rmDbar g K a p / (p - a) ∧
        0 < dd2 (orbitE (fun u => 1 - g * u) a) a p u ∧
        dd2 (orbitE (fun u => 1 - g * u) a) a p u ≤ rmE2 g a p := by
  have hE0a : orbitE (fun u => 1 - g * u) a a = 1 := by simp [orbitE]
  have hpa : 0 < p - a := sub_pos.2 hap
  have h1 : dd1 (orbitE (fun u => 1 - g * u) a) a p = rmE1 g a p := by
    unfold dd1 rmE1 rmE0p
    rw [hE0a]
  have hdd : ∀ x y, x ∈ Icc a p → y ∈ Icc a p → x < y →
      |dd1 (orbitE (rulersY g k) a) x y - dd1 (orbitE (fun u => 1 - g * u) a) x y|
        ≤ rmDbar g K a p := by
    intro x y hx hy hxy
    have hl := rmA_delta_lip ha hap hK hk hkK hym hy0m hx hy hxy.le
    have hyx : 0 < y - x := sub_pos.2 hxy
    have e : dd1 (orbitE (rulersY g k) a) x y - dd1 (orbitE (fun u => 1 - g * u) a) x y
        = ((orbitE (rulersY g k) a y - orbitE (fun u => 1 - g * u) a y)
          - (orbitE (rulersY g k) a x - orbitE (fun u => 1 - g * u) a x)) / (y - x) := by
      unfold dd1
      ring
    rw [e, abs_div, abs_of_pos hyx, div_le_iff₀ hyx]
    exact hl
  refine ⟨h1, ?_, ?_⟩
  · rw [← h1]
    exact hdd a p ⟨le_rfl, hap.le⟩ ⟨hap.le, le_rfl⟩ hap
  · intro u hu
    have hua := hdd a u ⟨le_rfl, hap.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have hup := hdd u p ⟨hu.1.le, hu.2.le⟩ ⟨hap.le, le_rfl⟩ hu.2
    refine ⟨?_, rmA_dd2_E0 hap hg hy0m hu⟩
    have e : dd2 (orbitE (rulersY g k) a) a p u - dd2 (orbitE (fun u => 1 - g * u) a) a p u
        = ((dd1 (orbitE (rulersY g k) a) u p - dd1 (orbitE (fun u => 1 - g * u) a) u p)
          - (dd1 (orbitE (rulersY g k) a) a u - dd1 (orbitE (fun u => 1 - g * u) a) a u))
            / (p - a) := by
      unfold dd2
      ring
    rw [e, abs_div, abs_of_pos hpa]
    apply div_le_div_of_nonneg_right ?_ hpa.le
    calc _ ≤ |dd1 (orbitE (rulersY g k) a) u p - dd1 (orbitE (fun u => 1 - g * u) a) u p|
          + |dd1 (orbitE (rulersY g k) a) a u - dd1 (orbitE (fun u => 1 - g * u) a) a u| :=
          abs_sub _ _
      _ ≤ rmDbar g K a p + rmDbar g K a p := add_le_add hup hua
      _ = 2 * rmDbar g K a p := by ring

end RMA

/-! ## Part RMB -/

section RMB

open intervalIntegral



/-- A step (mathematics): on `[a, p]` the concave quadratic `1 − γ₁u − K u²` (`K ≥ 0`) is at least
the smaller of its values at the two ends. -/
lemma rmB_concave_min (g K a p u : ℝ) (hK : 0 ≤ K) (hau : a ≤ u) (hup : u ≤ p) :
    min (1 - g * a - K * a ^ 2) (1 - g * p - K * p ^ 2) ≤ 1 - g * u - K * u ^ 2 := by
  rcases eq_or_lt_of_le (hau.trans hup) with hap | hap
  · have hua : u = a := le_antisymm (by rw [hap]; exact hup) hau
    rw [hua]
    exact min_le_left _ _
  · have h1 : min (1 - g * a - K * a ^ 2) (1 - g * p - K * p ^ 2) ≤ 1 - g * a - K * a ^ 2 :=
      min_le_left _ _
    have h2 : min (1 - g * a - K * a ^ 2) (1 - g * p - K * p ^ 2) ≤ 1 - g * p - K * p ^ 2 :=
      min_le_right _ _
    set m := min (1 - g * a - K * a ^ 2) (1 - g * p - K * p ^ 2)
    have hpa : 0 < p - a := sub_pos.mpr hap
    have hid : (p - a) * (1 - g * u - K * u ^ 2) = (p - u) * (1 - g * a - K * a ^ 2)
        + (u - a) * (1 - g * p - K * p ^ 2) + K * (u - a) * (p - u) * (p - a) := by ring
    have h3 : (p - u) * m ≤ (p - u) * (1 - g * a - K * a ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (u - a) * m ≤ (u - a) * (1 - g * p - K * p ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : 0 ≤ K * (u - a) * (p - u) * (p - a) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hau)) (sub_nonneg.mpr hup)) hpa.le
    have h6 : (p - a) * m ≤ (p - a) * (1 - g * u - K * u ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h6 hpa

/-- A step (mathematics): on `[a, p]` with `0 < a`, the rulers of the class are at least `y_m`, the
family member `1 − γ₁u` at least `y₀m`, and `|1/Y − 1/Y₀| ≤ K p²/(y_m·y₀m)`. -/
lemma rmB_rulers_bounds (g K a p : ℝ) (k : ℝ → ℝ) (ha : 0 < a) (hK : 0 ≤ K)
    (hkK : ∀ u ∈ Icc a p, |k u| ≤ K) (hym : 0 < rmYm g K a p) (hy0m : 0 < rmY0m g a p)
    (u : ℝ) (hu : u ∈ Icc a p) :
    rmYm g K a p ≤ rulersY g k u ∧ rmY0m g a p ≤ 1 - g * u ∧
      |1 / rulersY g k u - 1 / (1 - g * u)| ≤ K * p ^ 2 / (rmYm g K a p * rmY0m g a p) := by
  obtain ⟨hau, hup⟩ := hu
  have hk := hkK u ⟨hau, hup⟩
  have hkl : -K ≤ k u := (abs_le.mp hk).1
  have hY1 : 1 - g * u - K * u ^ 2 ≤ rulersY g k u := by
    unfold rulersY
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ k u + K)]
  have hYm : rmYm g K a p ≤ rulersY g k u := (rmB_concave_min g K a p u hK hau hup).trans hY1
  have hY0 : rmY0m g a p ≤ 1 - g * u := by
    have := rmB_concave_min g 0 a p u le_rfl hau hup
    unfold rmY0m
    simpa using this
  refine ⟨hYm, hY0, ?_⟩
  have hYpos : 0 < rulersY g k u := hym.trans_le hYm
  have hY0pos : 0 < 1 - g * u := hy0m.trans_le hY0
  have hYne := hYpos.ne'
  have hY0ne := hY0pos.ne'
  have heq : 1 / rulersY g k u - 1 / (1 - g * u) =
      -(u ^ 2 * k u) / (rulersY g k u * (1 - g * u)) := by
    rw [div_sub_div _ _ hYne hY0ne]
    congr 1
    unfold rulersY
    ring
  rw [heq, abs_div, abs_of_pos (mul_pos hYpos hY0pos), abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg u)]
  have hu0 : 0 ≤ u := ha.le.trans hau
  have hu2 : u ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hu0 hup 2
  apply div_le_div₀ (mul_nonneg hK (sq_nonneg p)) _ (mul_pos hym hy0m)
    (mul_le_mul hYm hY0 hy0m.le hYpos.le)
  calc u ^ 2 * |k u| ≤ p ^ 2 * K := mul_le_mul hu2 hk (abs_nonneg _) (sq_nonneg p)
    _ = K * p ^ 2 := by ring

/-- A step (mathematics): from `|y − E₁| ≤ D̄ < E₁`, `|x − x₀| ≤ 2D̄/L` and `0 < x₀ ≤ E₂`:
`y > 0` and `|x/y − x₀/E₁| ≤ 2D̄/(L(E₁ − D̄)) + E₂D̄/((E₁ − D̄)E₁)`. -/
lemma rmB_quotient_bound (x y x0 E1 D E2 L : ℝ) (hD : 0 ≤ D) (hDE : D < E1)
    (hy : |y - E1| ≤ D) (hx : |x - x0| ≤ 2 * D / L) (hL : 0 < L) (hx0 : 0 < x0)
    (hx0E : x0 ≤ E2) :
    0 < y ∧ |x / y - x0 / E1| ≤ 2 * D / (L * (E1 - D)) + E2 * D / ((E1 - D) * E1) := by
  have hE1 : 0 < E1 := hD.trans_lt hDE
  have hyl : E1 - D ≤ y := by linarith [(abs_le.mp hy).1]
  have hED : 0 < E1 - D := sub_pos.mpr hDE
  have hy0 : 0 < y := hED.trans_le hyl
  refine ⟨hy0, ?_⟩
  have hyne := hy0.ne'
  have hE1ne := hE1.ne'
  have hsplit : x / y - x0 / E1 = (x - x0) / y + x0 * (E1 - y) / (y * E1) := by
    field_simp
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hy0]
    calc |x - x0| / y ≤ (2 * D / L) / (E1 - D) :=
          div_le_div₀ (div_nonneg (by linarith) hL.le) hx hED hyl
      _ = 2 * D / (L * (E1 - D)) := by rw [div_div]
  · rw [abs_div, abs_of_pos (mul_pos hy0 hE1), abs_mul, abs_of_pos hx0, abs_sub_comm]
    exact div_le_div₀ (mul_nonneg (by linarith) hD)
      (mul_le_mul hx0E hy (abs_nonneg _) (hx0.le.trans hx0E))
      (mul_pos hED hE1) (mul_le_mul_of_nonneg_right hyl hE1.le)

/-- A step (mathematics): the identity behind step 5 of R2 (iii). -/
lemma rmB_inv_sqrt_split (Y Y0 s s0 : ℝ) (hY : Y ≠ 0) (hY0 : Y0 ≠ 0) (hs : 0 < s)
    (hs0 : 0 < s0) :
    1 / (Y * s) - 1 / (Y0 * s0) =
      (1 / Y - 1 / Y0) / s + (s0 ^ 2 - s ^ 2) / (Y0 * s * s0 * (s + s0)) := by
  have h1 := hs.ne'
  have h2 := hs0.ne'
  have h3 : s + s0 ≠ 0 := (add_pos hs hs0).ne'
  field_simp
  ring

/-- A step (mathematics): step 5 of R2 (iii), `|1/(Y√Π) − 1/(Y₀√Π₀)|` bounded by the bracket. -/
lemma rmB_step5 (Y Y0 P P0 ym y0m Pl P0l dP M : ℝ) (hym : 0 < ym) (hy0m : 0 < y0m)
    (hY : ym ≤ Y) (hY0 : y0m ≤ Y0) (hPl : 0 < Pl) (hP : Pl ≤ P) (hPl0 : Pl ≤ P0l)
    (hP0 : P0l ≤ P0) (hdP : |P - P0| ≤ dP) (hM : |1 / Y - 1 / Y0| ≤ M) :
    |1 / (Y * sqrt P) - 1 / (Y0 * sqrt P0)| ≤
      M / sqrt Pl + dP / (y0m * sqrt Pl * sqrt P0l * (sqrt Pl + sqrt P0l)) := by
  have hYp : 0 < Y := hym.trans_le hY
  have hY0p : 0 < Y0 := hy0m.trans_le hY0
  have hP0l : 0 < P0l := hPl.trans_le hPl0
  have hPp : 0 < P := hPl.trans_le hP
  have hP0p : 0 < P0 := hP0l.trans_le hP0
  have hsl : 0 < sqrt Pl := Real.sqrt_pos.mpr hPl
  have hs0l : 0 < sqrt P0l := Real.sqrt_pos.mpr hP0l
  have hs : sqrt Pl ≤ sqrt P := Real.sqrt_le_sqrt hP
  have hs0 : sqrt P0l ≤ sqrt P0 := Real.sqrt_le_sqrt hP0
  have hsp : 0 < sqrt P := hsl.trans_le hs
  have hs0p : 0 < sqrt P0 := hs0l.trans_le hs0
  rw [rmB_inv_sqrt_split Y Y0 (sqrt P) (sqrt P0) hYp.ne' hY0p.ne' hsp hs0p,
    Real.sq_sqrt hPp.le, Real.sq_sqrt hP0p.le]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hsp]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
    calc |1 / Y - 1 / Y0| / sqrt P ≤ M / sqrt P := div_le_div_of_nonneg_right hM hsp.le
      _ ≤ M / sqrt Pl := div_le_div_of_nonneg_left hM0 hsl hs
  · have hden : 0 < Y0 * sqrt P * sqrt P0 * (sqrt P + sqrt P0) :=
      mul_pos (mul_pos (mul_pos hY0p hsp) hs0p) (add_pos hsp hs0p)
    have hdenl : 0 < y0m * sqrt Pl * sqrt P0l * (sqrt Pl + sqrt P0l) :=
      mul_pos (mul_pos (mul_pos hy0m hsl) hs0l) (add_pos hsl hs0l)
    rw [abs_div, abs_of_pos hden, abs_sub_comm]
    have h1 : y0m * sqrt Pl ≤ Y0 * sqrt P := mul_le_mul hY0 hs hsl.le hY0p.le
    have h2 : y0m * sqrt Pl * sqrt P0l ≤ Y0 * sqrt P * sqrt P0 :=
      mul_le_mul h1 hs0 hs0l.le (mul_pos hY0p hsp).le
    have h3 : sqrt Pl + sqrt P0l ≤ sqrt P + sqrt P0 := add_le_add hs hs0
    exact div_le_div₀ ((abs_nonneg _).trans hdP) hdP hdenl
      (mul_le_mul h2 h3 (add_pos hsl hs0l).le (mul_pos (mul_pos hY0p hsp) hs0p).le)

/-- A step (mathematics): for `χ ∈ (0, π)` and `a < p`, `u(χ)` lies in `(a, p)`. -/
lemma rmB_orbitU_mem (a p χ : ℝ) (hap : a < p) (hχ : χ ∈ Ioo 0 π) : orbitU a p χ ∈ Ioo a p := by
  have h1 : cos χ < 1 := by
    have := Real.strictAntiOn_cos ⟨le_refl 0, pi_pos.le⟩ ⟨hχ.1.le, hχ.2.le⟩ hχ.1
    simpa using this
  have h2 : -1 < cos χ := by
    have := Real.strictAntiOn_cos ⟨hχ.1.le, hχ.2.le⟩ ⟨pi_pos.le, le_refl π⟩ hχ.2
    simpa using this
  have hpa : 0 < p - a := sub_pos.mpr hap
  unfold orbitU
  constructor
  · nlinarith [mul_pos hpa (sub_pos.mpr h1)]
  · nlinarith [mul_pos hpa (by linarith : 0 < cos χ + 1)]

/-- A step (mathematics): `u(χ)` is continuous. -/
lemma rmB_orbitU_continuous (a p : ℝ) : Continuous (orbitU a p) := by
  unfold orbitU
  fun_prop

/-- A step (mathematics): the integrand of the turn is interval integrable on `[0, π]` when `Y` is
measurable with `Y ≥ c > 0` on `[a, p]` and `Π ≥ P > 0` on `(a, p)`. -/
lemma rmB_integrand_intervalIntegrable (Y : ℝ → ℝ) (a p c P : ℝ) (hap : a < p)
    (hY : Measurable Y) (hc : 0 < c) (hYc : ∀ u ∈ Icc a p, c ≤ Y u) (hP : 0 < P)
    (hPi : ∀ u ∈ Ioo a p, P ≤ orbitPi (orbitE Y a) a p u) :
    IntervalIntegrable
      (fun χ => 1 / (Y (orbitU a p χ) * sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ))) - 1)
      volume 0 π := by
  have hU : ∀ χ ∈ Ioo 0 π, orbitU a p χ ∈ Ioo a p := fun χ hχ => rmB_orbitU_mem a p χ hap hχ
  have hint1 : IntegrableOn (fun t => 1 / Y t) (uIcc a p) := by
    rw [uIcc_of_le hap.le]
    refine IntegrableOn.of_bound measure_Icc_lt_top
      ((measurable_const.div hY).aestronglyMeasurable) (1 / c) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
    have hYt : 0 < Y t := hc.trans_le (hYc t ht)
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hYt)]
    exact one_div_le_one_div_of_le hc (hYc t ht)
  have hcont : ContinuousOn (fun u => ∫ t in a..u, 1 / Y t) (Icc a p) := by
    have := intervalIntegral.continuousOn_primitive_interval hint1
    rwa [uIcc_of_le hap.le] at this
  have hE : ContinuousOn (orbitE Y a) (Icc a p) := by
    unfold orbitE
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont)
  have hE' : ContinuousOn (orbitE Y a) (Ioo a p) := hE.mono Ioo_subset_Icc_self
  have hPicont : ContinuousOn (fun u => orbitPi (orbitE Y a) a p u) (Ioo a p) := by
    unfold orbitPi dd2 dd1
    refine continuousOn_const.sub ((continuousOn_const.mul ?_).div_const _)
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.sub ?_ ?_
    · exact (continuousOn_const.sub hE').div (continuousOn_const.sub continuousOn_id)
        (fun u hu => sub_ne_zero.mpr (ne_of_gt hu.2))
    · exact (hE'.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
        (fun u hu => sub_ne_zero.mpr (ne_of_gt hu.1))
  have hcomp : ContinuousOn (fun χ => sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ))) (Ioo 0 π) :=
    Real.continuous_sqrt.comp_continuousOn
      (hPicont.comp (rmB_orbitU_continuous a p).continuousOn (fun χ hχ => hU χ hχ))
  have hm1 : AEMeasurable (fun χ => Y (orbitU a p χ)) (volume.restrict (Ioo 0 π)) :=
    (hY.comp (rmB_orbitU_continuous a p).measurable).aemeasurable
  have hm2 : AEMeasurable (fun χ => sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ)))
      (volume.restrict (Ioo 0 π)) := hcomp.aemeasurable measurableSet_Ioo
  have hm : AEStronglyMeasurable
      (fun χ => 1 / (Y (orbitU a p χ) * sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ))) - 1)
      (volume.restrict (Ioo 0 π)) :=
    ((aemeasurable_const.div (hm1.mul hm2)).sub aemeasurable_const).aestronglyMeasurable
  have hIoo : IntegrableOn
      (fun χ => 1 / (Y (orbitU a p χ) * sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ))) - 1)
      (Ioo 0 π) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top hm (1 / (c * sqrt P) + 1) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun χ hχ => ?_)
    have hu := hU χ hχ
    have hYu : c ≤ Y (orbitU a p χ) := hYc _ (Ioo_subset_Icc_self hu)
    have hPu : P ≤ orbitPi (orbitE Y a) a p (orbitU a p χ) := hPi _ hu
    have hsP : 0 < sqrt P := Real.sqrt_pos.mpr hP
    have hs : sqrt P ≤ sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ)) := Real.sqrt_le_sqrt hPu
    have hden : c * sqrt P ≤ Y (orbitU a p χ) * sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ)) :=
      mul_le_mul hYu hs hsP.le (hc.le.trans hYu)
    have hcP : 0 < c * sqrt P := mul_pos hc hsP
    have hq0 : 0 < 1 / (Y (orbitU a p χ) * sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ))) :=
      one_div_pos.mpr (hcP.trans_le hden)
    have hq1 : 1 / (Y (orbitU a p χ) * sqrt (orbitPi (orbitE Y a) a p (orbitU a p χ)))
        ≤ 1 / (c * sqrt P) := one_div_le_one_div_of_le hcP hden
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hIoo

/-- **L3 (iii). What the second coefficient can add to the turn of a bound orbit, bounded**
(`RULERS_ALL.md`, R2 (iii); Document 12, 3.5 (iv′)).

For every `γ₁ > −1` (`g`, `hg`), `K ≥ 0` (`hK`), `0 < a < p` (the turning points `u_a`, `u_p`), every
measurable `k` (`hk`) with `|k| ≤ K` on `[a, p]` (`hkK`: the second coefficient bounded across the
orbit), under the four positivity conditions `y_m > 0`, `y₀m > 0`, `E₁ > D̄`, `Π_lo > 0` (`hym`,
`hy0m`, `hE1`, `hPi`): `|Θ(Y) − Θ(Y₀)| ≤ R_M(K, γ₁, a, p)`, with `Θ` the turn per revolution
(`orbitTurn` with `Ẽ` normalized at `a`, which by `orbit_turn_rulers_on_orbit` (b) is the turn with
`E = 1/f² = e^(2Λ)`, the one fixed number (object (2): IMPORT, comparison side, the premise under
test), for every rulers with `1/Y` integrable on `(0, a)`, which `f = e^(−Λ)` asks there (`hint0` of
(b); its `hint`, on `(a, p)`, follows from the hypotheses here)), `Y = 1 − γ₁u + u²k(u)`,
`Y₀ = 1 − γ₁u` the family member
with the same slope, and `R_M` as `remainderRM` (the derivation's formula; every quantity in it is a
definition of this file). It is an inequality that holds for every such `k`, not a truncated series,
and it uses nothing of `k` but its measurability and its bound on `[a, p]`. Mathematics.

Class (G3): every `γ₁ > −1`, `K`, `a < p`, every measurable `k` of the bound; no number but those the
formula produces, no special place (there is no difference between inside and outside L). Which of
Einstein's objects it tests: object (2), through `Ẽ = e^(2∫ₐᵘ dt/Y)`. The premise of general relativity
it bears on: module text. Gate: G1 Document 12, 3.5 (iv′) (Mercury's turn for every rulers of the
class); G2 none on file; G3 GENERAL in the rulers; G4 pass; G5 answers "other rulers might fit both"
by the general statement; G6 at `K = 0` gives `R_M = 0`, the family's own turn; G7 needed (Mercury's
side of every threshold); G8 N; G9 the derivation's R2 (iii). -/
theorem orbit_turn_remainder_bound (g K a p : ℝ) (k : ℝ → ℝ) (ha : 0 < a) (hap : a < p)
    (hg : -1 < g) (hK : 0 ≤ K) (hk : Measurable k) (hkK : ∀ u ∈ Icc a p, |k u| ≤ K)
    (hym : 0 < rmYm g K a p) (hy0m : 0 < rmY0m g a p) (hE1 : rmDbar g K a p < rmE1 g a p)
    (hPi : 0 < rmPilo g K a p) :
    |orbitTurn (rulersY g k) (orbitE (rulersY g k) a) a p
        - orbitTurn (fun u => 1 - g * u) (orbitE (fun u => 1 - g * u) a) a p|
      ≤ remainderRM g K a p := by
  obtain ⟨hy0, hy, hu⟩ :=
    orbitE_divided_difference_bounds g K a p k ha hap hg hK hk hkK hym hy0m
  have hpa : 0 < p - a := sub_pos.mpr hap
  have hsum : 0 < a + p := by linarith
  have hE0p : 0 < rmE0p g a p := by unfold rmE0p orbitE; exact exp_pos _
  have hell : 0 ≤ rmEll g K a p := by
    unfold rmEll
    have h3 : a ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ ha.le hap.le 3
    exact div_nonneg (mul_nonneg hK (by linarith))
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hym) hy0m).le
  have hD : 0 ≤ rmDbar g K a p := by
    unfold rmDbar
    have hex : 1 ≤ exp (2 * rmEll g K a p) := Real.one_le_exp (by linarith)
    refine add_nonneg (div_nonneg ?_ (mul_pos hym hy0m).le) (div_nonneg ?_ hy0m.le)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE0p.le)
        (exp_pos _).le) hK) (sq_nonneg p)
    · exact mul_nonneg (mul_nonneg (by norm_num) hE0p.le) (by linarith)
  have hE1pos : 0 < rmE1 g a p := hD.trans_lt hE1
  have hE2 : 0 ≤ rmE2 g a p := by
    unfold rmE2
    exact div_nonneg (mul_nonneg (by linarith) hE0p.le) (sq_nonneg _)
  have hEta : 0 ≤ rmEta g K a p := by
    unfold rmEta
    exact add_nonneg (div_nonneg (by linarith) (mul_pos hpa (sub_pos.mpr hE1)).le)
      (div_nonneg (mul_nonneg hE2 hD) (mul_pos (sub_pos.mpr hE1) hE1pos).le)
  have hDPi : 0 ≤ rmDPi g K a p := by
    unfold rmDPi
    exact mul_nonneg hsum.le hEta
  have hlo : rmPilo g K a p ≤ rmPi0lo g a p := by
    unfold rmPilo
    linarith
  -- the pointwise bounds on `(a, p)`
  have hpoint : ∀ u ∈ Ioo a p,
      rmPilo g K a p ≤ orbitPi (orbitE (rulersY g k) a) a p u ∧
      rmPi0lo g a p ≤ orbitPi (orbitE (fun u => 1 - g * u) a) a p u ∧
      |1 / (rulersY g k u * sqrt (orbitPi (orbitE (rulersY g k) a) a p u))
          - 1 / ((1 - g * u) * sqrt (orbitPi (orbitE (fun u => 1 - g * u) a) a p u))|
        ≤ K * p ^ 2 / (rmYm g K a p * rmY0m g a p) / sqrt (rmPilo g K a p)
          + rmDPi g K a p / (rmY0m g a p * sqrt (rmPilo g K a p) * sqrt (rmPi0lo g a p)
            * (sqrt (rmPilo g K a p) + sqrt (rmPi0lo g a p))) := by
    intro u hu'
    obtain ⟨hx, hx0, hx0E⟩ := hu u hu'
    obtain ⟨hypos, hq⟩ := rmB_quotient_bound _ _ _ _ _ _ _ hD hE1 hy hx hpa hx0 hx0E
    have hdiff : orbitPi (orbitE (rulersY g k) a) a p u
        - orbitPi (orbitE (fun u => 1 - g * u) a) a p u =
        -(a + p) * (dd2 (orbitE (rulersY g k) a) a p u / dd1 (orbitE (rulersY g k) a) a p
          - dd2 (orbitE (fun u => 1 - g * u) a) a p u / rmE1 g a p) := by
      unfold orbitPi
      rw [hy0]
      ring
    have hPiD : |orbitPi (orbitE (rulersY g k) a) a p u
        - orbitPi (orbitE (fun u => 1 - g * u) a) a p u| ≤ rmDPi g K a p := by
      rw [hdiff, abs_mul, abs_neg, abs_of_pos hsum]
      unfold rmDPi rmEta
      exact mul_le_mul_of_nonneg_left hq hsum.le
    have hPi0 : rmPi0lo g a p ≤ orbitPi (orbitE (fun u => 1 - g * u) a) a p u := by
      unfold orbitPi rmPi0lo
      rw [hy0]
      have : (a + p) * dd2 (orbitE (fun u => 1 - g * u) a) a p u / rmE1 g a p
          ≤ (a + p) * rmE2 g a p / rmE1 g a p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx0E hsum.le) hE1pos.le
      linarith
    have hPiu : rmPilo g K a p ≤ orbitPi (orbitE (rulersY g k) a) a p u := by
      have := (abs_le.mp hPiD).1
      unfold rmPilo
      linarith
    obtain ⟨hYm, hY0m, hM⟩ :=
      rmB_rulers_bounds g K a p k ha hK hkK hym hy0m u (Ioo_subset_Icc_self hu')
    exact ⟨hPiu, hPi0, rmB_step5 _ _ _ _ _ _ _ _ _ _ hym hy0m hYm hY0m hPi hPiu hlo hPi0 hPiD hM⟩
  -- integrability of the two integrands
  have hYmeas : Measurable (rulersY g k) := by
    unfold rulersY
    fun_prop
  have hY0meas : Measurable (fun u : ℝ => 1 - g * u) := by fun_prop
  have hFint := rmB_integrand_intervalIntegrable (rulersY g k) a p (rmYm g K a p)
    (rmPilo g K a p) hap hYmeas hym
    (fun u hu => (rmB_rulers_bounds g K a p k ha hK hkK hym hy0m u hu).1) hPi
    (fun u hu => (hpoint u hu).1)
  have hF0int := rmB_integrand_intervalIntegrable (fun u => 1 - g * u) a p (rmY0m g a p)
    (rmPilo g K a p) hap hY0meas hy0m
    (fun u hu => (rmB_rulers_bounds g K a p k ha hK hkK hym hy0m u hu).2.1) hPi
    (fun u hu => hlo.trans (hpoint u hu).2.1)
  -- the bound almost everywhere on `(0, π]`
  have hae : ∀ᵐ χ ∂(volume : Measure ℝ), χ ∈ Set.uIoc 0 π →
      ‖(1 / (rulersY g k (orbitU a p χ)
            * sqrt (orbitPi (orbitE (rulersY g k) a) a p (orbitU a p χ))) - 1)
        - (1 / ((1 - g * orbitU a p χ)
            * sqrt (orbitPi (orbitE (fun u => 1 - g * u) a) a p (orbitU a p χ))) - 1)‖
        ≤ K * p ^ 2 / (rmYm g K a p * rmY0m g a p) / sqrt (rmPilo g K a p)
          + rmDPi g K a p / (rmY0m g a p * sqrt (rmPilo g K a p) * sqrt (rmPi0lo g a p)
            * (sqrt (rmPilo g K a p) + sqrt (rmPi0lo g a p))) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton π)] with χ hχ hχI
    rw [uIoc_of_le pi_pos.le] at hχI
    have hχne : χ ≠ π := hχ
    have hχ' : χ ∈ Ioo 0 π := ⟨hχI.1, lt_of_le_of_ne hχI.2 hχne⟩
    rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]
    exact (hpoint _ (rmB_orbitU_mem a p χ hap hχ')).2.2
  simp only [orbitTurn]
  rw [← mul_sub, ← intervalIntegral.integral_sub hFint hF0int, abs_mul, abs_two]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos pi_pos] at hnorm
  calc _ ≤ 2 * ((K * p ^ 2 / (rmYm g K a p * rmY0m g a p) / sqrt (rmPilo g K a p)
          + rmDPi g K a p / (rmY0m g a p * sqrt (rmPilo g K a p) * sqrt (rmPi0lo g a p)
            * (sqrt (rmPilo g K a p) + sqrt (rmPi0lo g a p)))) * π) :=
        mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = remainderRM g K a p := by
        unfold remainderRM
        ring

/-- A member of the class of `orbit_turn_remainder_bound`: `γ₁ = 0`, `K = 0`, `k = 0`,
`a = 1/100`, `p = 1/50` meet every hypothesis. -/
theorem orbit_turn_remainder_bound_member :
    ∃ g K a p : ℝ, ∃ k : ℝ → ℝ, 0 < a ∧ a < p ∧ -1 < g ∧ 0 ≤ K ∧ Measurable k ∧
      (∀ u ∈ Set.Icc a p, |k u| ≤ K) ∧ 0 < rmYm g K a p ∧ 0 < rmY0m g a p ∧
      rmDbar g K a p < rmE1 g a p ∧ 0 < rmPilo g K a p := by
  have hE0 : rmE0p 0 (1 / 100) (1 / 50) = exp (1 / 50) := by
    unfold rmE0p orbitE
    simp
    norm_num
  set e := exp (1 / 50 : ℝ) with he
  have he1 : 1 / 50 + 1 ≤ e := Real.add_one_le_exp _
  have he3 : e ≤ 3 := by
    have h1 : e ≤ exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  have hYm : rmYm 0 0 (1 / 100) (1 / 50) = 1 := by unfold rmYm; norm_num
  have hY0m : rmY0m 0 (1 / 100) (1 / 50) = 1 := by unfold rmY0m; norm_num
  have hEll : rmEll 0 0 (1 / 100) (1 / 50) = 0 := by unfold rmEll; simp
  have hD : rmDbar 0 0 (1 / 100) (1 / 50) = 0 := by unfold rmDbar; rw [hEll]; simp
  have hE1 : rmE1 0 (1 / 100) (1 / 50) = 100 * (e - 1) := by unfold rmE1; rw [hE0]; ring
  have hE2 : rmE2 0 (1 / 100) (1 / 50) = 2 * e := by unfold rmE2; rw [hE0]; ring
  have hEta : rmEta 0 0 (1 / 100) (1 / 50) = 0 := by unfold rmEta; rw [hD]; simp
  have hDPi : rmDPi 0 0 (1 / 100) (1 / 50) = 0 := by unfold rmDPi; rw [hEta]; simp
  refine ⟨0, 0, 1 / 100, 1 / 50, fun _ => 0, by norm_num, by norm_num, by norm_num, le_rfl,
    measurable_const, fun u _ => by simp, by rw [hYm]; norm_num, by rw [hY0m]; norm_num, ?_, ?_⟩
  · rw [hD, hE1]
    linarith
  · unfold rmPilo rmPi0lo
    rw [hDPi, hE2, hE1]
    have hle : (1 / 100 + 1 / 50) * (2 * e) / (100 * (e - 1))
        ≤ (1 / 100 + 1 / 50) * (2 * 3) / (100 * (1 / 50)) :=
      div_le_div₀ (by norm_num) (by nlinarith) (by norm_num) (by linarith)
    have hval : (1 / 100 + 1 / 50 : ℝ) * (2 * 3) / (100 * (1 / 50)) = 9 / 100 := by norm_num
    linarith

end RMB

/-- **The variable's inverse `U` exists, for every closest approach** (a step of L2 (iii)). For every
`u₀ > 0` there is `U` with `U(w) ∈ (0, u₀]` and `U(w)·√(1 − 2U(w)) = w` for every
`w ∈ (0, u₀√(1 − 2u₀))` (the intermediate value theorem on `w(u) = u√(1 − 2u)`, continuous on
`[0, u₀]` with `w(0) = 0`). So `light_turn_enclosure_variable`, stated for every such `U`, is not empty
at any `u₀ ≤ u* < 1/3`. Mathematics. Class (G3): every `u₀ > 0`; no special place. Gate: G3
GENERAL; G7 needed (no enclosure is empty); G8 a step. -/
theorem light_turn_enclosure_variable_inverse_exists (u0 : ℝ) (hu0 : 0 < u0) :
    ∃ U : ℝ → ℝ, ∀ w ∈ Ioo 0 (u0 * sqrt (1 - 2 * u0)),
      U w ∈ Ioc 0 u0 ∧ U w * sqrt (1 - 2 * U w) = w := by
  have hcont : ContinuousOn (fun u : ℝ => u * sqrt (1 - 2 * u)) (Icc 0 u0) := by fun_prop
  refine ⟨Function.invFunOn (fun u : ℝ => u * sqrt (1 - 2 * u)) (Ioo 0 u0), fun w hw => ?_⟩
  have hex : ∃ u ∈ Ioo 0 u0, (fun u : ℝ => u * sqrt (1 - 2 * u)) u = w := by
    have := intermediate_value_Ioo hu0.le hcont
    simp only [zero_mul] at this
    exact this hw
  obtain ⟨hmem, heq⟩ := Function.invFunOn_pos hex
  exact ⟨Ioo_subset_Ioc_self hmem, heq⟩

end Proofs.General.RulersAll

#print axioms Proofs.General.RulersAll.light_time_coefficient_every_rulers
#print axioms Proofs.General.RulersAll.light_time_coefficient_every_rulers_member
#print axioms Proofs.General.RulersAll.light_turn_representation_every_clock
#print axioms Proofs.General.RulersAll.light_turn_representation
#print axioms Proofs.General.RulersAll.light_turn_representation_every_clock_member
#print axioms Proofs.General.RulersAll.light_turn_representation_member
#print axioms Proofs.General.RulersAll.light_turn_enclosure
#print axioms Proofs.General.RulersAll.light_turn_bound_slope_le_minus_one
#print axioms Proofs.General.RulersAll.light_turn_inverse_exists
#print axioms Proofs.General.RulersAll.light_turn_enclosure_inverse_exists
#print axioms Proofs.General.RulersAll.light_turn_bound_slope_le_minus_one_inverse_exists
#print axioms Proofs.General.RulersAll.light_turn_enclosure_member
#print axioms Proofs.General.RulersAll.light_turn_bound_slope_le_minus_one_member
#print axioms Proofs.General.RulersAll.orbit_turn_divided_difference
#print axioms Proofs.General.RulersAll.orbit_turn_rulers_on_orbit
#print axioms Proofs.General.RulersAll.light_turn_enclosure_variable
#print axioms Proofs.General.RulersAll.light_turn_enclosure_variable_member
#print axioms Proofs.General.RulersAll.orbit_turn_divided_difference_member
#print axioms Proofs.General.RulersAll.orbit_turn_rulers_on_orbit_member
#print axioms Proofs.General.RulersAll.orbitE_divided_difference_bounds
#print axioms Proofs.General.RulersAll.orbit_turn_remainder_bound
#print axioms Proofs.General.RulersAll.orbit_turn_remainder_bound_member
#print axioms Proofs.General.RulersAll.light_turn_enclosure_variable_inverse_exists
