import Mathlib
import Proofs.FieldEquations.SeveralBodies

/-!
# FIELD-1 · Moving: when the amount of energy moves

Module `Proofs.FieldEquations.Moving` (FIELD-1, piece 4). Imports Mathlib and
`Proofs.FieldEquations.SeveralBodies`.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The draft *Curved Space from f · dr*, v5.1, section 13, lines 15− and 16− (red, comparison side)
and 22+ to 24+ (green):
* 15− `□ q̄_μν = −(16πG/c⁴) T_μν`; 16− "A change of the metric moves at the speed c, and general
  relativity reads such a wave as carrying energy and momentum away (Section 5, part 13)."
* 22+ `F(x, T) = 1 − Σₐ Lₐ(T)/|x − xₐ(T)|`; 23+ `dP/dT = Σᵢ Fᵢ(T) = 0`; 24+ Premise 6: "The
  rulers are updated instantaneously (not transferred via information carried by light and at the
  speed of light)."

## Contents

1. `Premise6Law` (the frame's law at the moment `T` holds the places and amounts of energy at that
   `T`) and `sum_every_moment`: `F(x, T) = 1 − Σₐ Lₐ(T)/|x − xₐ(T)|` at every `T`;
   `harmonic_every_moment`: `∇²F = 0` between the bodies at every `T`.
2. The exact parting from a wave with the speed `c`: `instant_sum_not_wave`. For a body in uniform
   motion the sum at every moment has `∇²F = 0` and `∂²F/∂T² ≠ 0`, so
   `(∇² − c⁻²∂²/∂T²)F = 2Lv²/(c²(X₀ − vT)³) ≠ 0`: the one term `−(1/c²)∂²/∂T²` is the difference.
3. CS-A23, the forces add up to zero at every moment, exactly, at every strength:
   `forces_sum_zero` (from the amount of energy as one function of the places at one `T`, unchanged
   by a common shift), `momentum_conserved`, `newton_forces_cancel` (the leading order).
4. Section 14, part 3: the body that comes apart with no light. `split_forces`: at the same moment
   the halves feel `−Kq` and the other body `+Kq`, `K = Gm₁m₂/d²`, `q = (1 + s²/d²)^{−3/2}`;
   `waiting_force_breaks_momentum`: a force that waited for light leaves `K(1 − q) > 0`.
5. CS-A24: `zero_momentum_frame_unique`.
-/

open Filter Topology

namespace Proofs.FieldEquations

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant

/-! ## 1. The sum at every moment -/

/-- Premise 6, as it enters the law of gravity of the frame at `x` at the moment `T`: the gradient
it holds is built from each body's place `X T a` and amount of energy `M T a` at that same `T`. A
hypothesis form of the premise; the premise's own words are in the module header. -/
def Premise6Law {ι : Type*} [Fintype ι] (c G : ℝ) (M : ℝ → ι → ℝ) (X : ℝ → ι → E3)
    (f : ℝ → E3 → ℝ) (gHold : ℝ → E3 → E3 →L[ℝ] ℝ) : Prop :=
  ∀ T x, (∀ a, x ≠ X T a) →
    HasFDerivAt (f T) ((1 / c ^ 2) • gHold T x) x ∧
      gHold T x = (1 / f T x ^ 1) • ∑ a, (G * M T a / gridDist x (X T a) ^ 3) •
        ∑ i, (x i - X T a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

/-- **MV-1.** With premise 6, at every moment `T`:
`F(x, T) = f(T, x)² = 1 − Σₐ Lₐ(T)/|x − xₐ(T)|`, `Lₐ(T) = 2G𝓜ₐ(T)/c²`, at every place off the
bodies. -/
theorem sum_every_moment {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0) (M : ℝ → ι → ℝ)
    (X : ℝ → ι → E3) (f : ℝ → E3 → ℝ) (gHold : ℝ → E3 → E3 →L[ℝ] ℝ)
    (hpos : ∀ T x, (∀ a, x ≠ X T a) → f T x ≠ 0)
    (h6 : Premise6Law c G M X f gHold)
    (hfar : ∀ T, Tendsto (f T) (cocompact E3) (𝓝 1)) :
    ∀ T x, (∀ a, x ≠ X T a) → f T x ^ 2 = pointSum (fun a => 2 * G * M T a / c ^ 2) (X T) x :=
  fun T => several_bodies_F c G hc (M T) (X T) (f T) (gHold T) (hpos T)
    (fun x hx => (h6 T x hx).1) (fun x hx => (h6 T x hx).2) (hfar T)

/-- **MV-2.** Between the bodies, at every moment `T`, the clock of the sum has `∇²F = 0`. -/
theorem harmonic_every_moment {ι : Type*} [Fintype ι] (L : ℝ → ι → ℝ) (X : ℝ → ι → E3) (T : ℝ)
    (x : E3) (hx : ∀ a, x ≠ X T a) : lap3 (pointSum (L T) (X T)) x = 0 :=
  lap3_pointSum (L T) (X T) x hx

/-! ## 2. The exact parting from a wave with the speed `c` -/

/-- One body in uniform motion along the first axis, `x₁(T) = (vT, 0, 0)`. -/
def movingPlace (v T : ℝ) : E3 := ![v * T, 0, 0]

/-- The second time derivative of `F(·, x)` at `T`. -/
noncomputable def timeD2 (F : ℝ → E3 → ℝ) (T : ℝ) (x : E3) : ℝ :=
  deriv (deriv (fun s => F s x)) T

theorem gridDist_axis (X₀ v T : ℝ) (h : v * T < X₀) :
    gridDist ![X₀, 0, 0] (movingPlace v T) = X₀ - v * T := by
  unfold gridDist movingPlace
  simp [Fin.sum_univ_three]
  rw [Real.sqrt_sq (by linarith)]

/-- **MV-3.** The sum at every moment is not a solution of the equation with the speed `c`. For one
body with the length `L` of its amount of energy in uniform motion at the speed `v ≠ 0`, at a place
`(X₀, 0, 0)` ahead of it: `∇²F = 0` at every moment, `∂²F/∂T² = −2Lv²/(X₀ − vT)³`, and so
`(∇² − c⁻²∂²/∂T²)F = 2Lv²/(c²(X₀ − vT)³) ≠ 0`. The difference between the two equations for the
clock is the one term `−(1/c²)∂²F/∂T²`, which general relativity's first-order equations carry
(comparison side) and the sum at every moment does not. -/
theorem instant_sum_not_wave (L v c X₀ T₀ : ℝ) (hL : L ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (hX : v * T₀ < X₀) :
    let F : ℝ → E3 → ℝ := fun T => pointSum (fun _ : Fin 1 => L) (fun _ => movingPlace v T)
    lap3 (F T₀) ![X₀, 0, 0] = 0 ∧
      timeD2 F T₀ ![X₀, 0, 0] = -(2 * L * v ^ 2 / (X₀ - v * T₀) ^ 3) ∧
      lap3 (F T₀) ![X₀, 0, 0] - timeD2 F T₀ ![X₀, 0, 0] / c ^ 2 =
        2 * L * v ^ 2 / (c ^ 2 * (X₀ - v * T₀) ^ 3) ∧
      lap3 (F T₀) ![X₀, 0, 0] - timeD2 F T₀ ![X₀, 0, 0] / c ^ 2 ≠ 0 := by
  intro F
  have hne : ∀ a : Fin 1, (![X₀, 0, 0] : E3) ≠ movingPlace v T₀ := by
    intro a h
    have := congrFun h 0
    simp [movingPlace] at this
    linarith
  have hlap : lap3 (F T₀) ![X₀, 0, 0] = 0 := lap3_pointSum _ _ _ hne
  have hpos : 0 < X₀ - v * T₀ := by linarith
  -- near `T₀` the clock at the place is `1 − L/(X₀ − vT)`
  have hev : ∀ᶠ T in 𝓝 T₀, v * T < X₀ := by
    have hc' : Continuous fun T : ℝ => v * T := by fun_prop
    exact hc'.continuousAt.eventually (gt_mem_nhds hX)
  have hloc : ∀ T, v * T < X₀ → F T ![X₀, 0, 0] = 1 - L / (X₀ - v * T) := by
    intro T hT
    simp only [F, pointSum, Fin.sum_univ_one]
    rw [gridDist_axis X₀ v T hT]
  have hd1 : ∀ T, v * T < X₀ → HasDerivAt (fun s => 1 - L / (X₀ - v * s))
      (-(L * v / (X₀ - v * T) ^ 2)) T := by
    intro T hT
    have hp : X₀ - v * T ≠ 0 := by linarith
    have h := (((hasDerivAt_id' T).const_mul v).const_sub X₀).inv hp |>.const_mul L |>.const_sub 1
    convert h using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp
  have hd2 : HasDerivAt (fun T => -(L * v / (X₀ - v * T) ^ 2))
      (-(2 * L * v ^ 2 / (X₀ - v * T₀) ^ 3)) T₀ := by
    have hp : X₀ - v * T₀ ≠ 0 := hpos.ne'
    have h := ((((hasDerivAt_id' T₀).const_mul v).const_sub X₀).fun_pow 2).inv (pow_ne_zero 2 hp)
      |>.const_mul (L * v) |>.neg
    convert h using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp
      ring
  have htime : timeD2 F T₀ ![X₀, 0, 0] = -(2 * L * v ^ 2 / (X₀ - v * T₀) ^ 3) := by
    unfold timeD2
    have hderiv : deriv (fun s => F s ![X₀, 0, 0]) =ᶠ[𝓝 T₀]
        fun T => -(L * v / (X₀ - v * T) ^ 2) := by
      have hev2 : ∀ᶠ T in 𝓝 T₀, ∀ᶠ s in 𝓝 T, v * s < X₀ := hev.eventually_nhds
      filter_upwards [hev, hev2] with T hT hT2
      have heq2 : (fun s => F s ![X₀, 0, 0]) =ᶠ[𝓝 T] fun s => 1 - L / (X₀ - v * s) := by
        filter_upwards [hT2] with s hs using hloc s hs
      rw [heq2.deriv_eq]
      exact (hd1 T hT).deriv
    rw [hderiv.deriv_eq]
    exact hd2.deriv
  have hval : lap3 (F T₀) ![X₀, 0, 0] - timeD2 F T₀ ![X₀, 0, 0] / c ^ 2 =
      2 * L * v ^ 2 / (c ^ 2 * (X₀ - v * T₀) ^ 3) := by
    rw [hlap, htime]
    field_simp
    ring
  refine ⟨hlap, htime, hval, ?_⟩
  rw [hval]
  have : 0 < (X₀ - v * T₀) ^ 3 := pow_pos hpos 3
  have : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  positivity

/-! ## 3. CS-A23: the forces add up to zero at every moment, exactly -/

/-- **MV-4.** The amount of energy `B` of the arrangement at the moment `T` is one function of where
the bodies are at that `T`; nothing outside the closed surface acts, so shifting every body by the
same step `u` does not change it. Then the forces `Fᵢ = −c² ∂B/∂xᵢ` add up to zero, in every
direction, for any number of bodies, at every strength, whatever terms `B` has beyond Newton's. -/
theorem forces_sum_zero {n : ℕ} (c : ℝ) (B : (Fin n → E3) → ℝ) (P : Fin n → E3)
    (B' : (Fin n → E3) →L[ℝ] ℝ) (hB : HasFDerivAt B B' P)
    (hshift : ∀ u : E3, ∀ t : ℝ, B (P + t • fun _ => u) = B P) (u : E3) :
    ∑ i, -(c ^ 2 * B' (Pi.single i u)) = 0 := by
  have hline : HasDerivAt (fun t : ℝ => B (P + t • fun _ => u)) (B' fun _ => u) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => P + t • fun _ : Fin n => u) (fun _ => u) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const (fun _ : Fin n => u)).const_add P
      simpa using this
    have hB0 : HasFDerivAt B B' (P + (0 : ℝ) • fun _ => u) := by simpa using hB
    exact hB0.comp_hasDerivAt 0 hlin
  have hconst : HasDerivAt (fun t : ℝ => B (P + t • fun _ => u)) 0 0 := by
    have : (fun t : ℝ => B (P + t • fun _ => u)) = fun _ => B P := funext fun t => hshift u t
    rw [this]
    exact hasDerivAt_const 0 (B P)
  have h0 : B' (fun _ => u) = 0 := hline.unique hconst
  have hsplit : (fun _ : Fin n => u) = ∑ i, Pi.single i u := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsplit, map_sum] at h0
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, h0, mul_zero, neg_zero]

/-- **MV-5.** Each body's momentum changes by the force on it, `dpᵢ/dT = Fᵢ(T)` (`hp`: IMPORT,
A4); with `Σᵢ Fᵢ(T) = 0` at every moment (`hF`: MV-4, `forces_sum_zero`, with forces as the
derivative of an amount, IMPORT, msg_925; the amount at the moment `T`: STUB-D5-2), the total
momentum `P = Σᵢ pᵢ` does not change, for every number of bodies. -/
theorem momentum_conserved {n : ℕ} (p F : Fin n → ℝ → E3)
    (hp : ∀ i T, HasDerivAt (p i) (F i T) T) (hF : ∀ T, ∑ i, F i T = 0) (T₁ T₂ : ℝ) :
    ∑ i, p i T₁ = ∑ i, p i T₂ := by
  have hd : ∀ T, HasDerivAt (fun T => ∑ i, p i T) 0 T := by
    intro T
    have := HasDerivAt.sum (u := Finset.univ) fun i _ => hp i T
    rw [hF T] at this
    convert this using 1
    funext s
    simp [Finset.sum_apply]
  have hdiff : Differentiable ℝ (fun T => ∑ i, p i T) := fun T => (hd T).differentiableAt
  have := is_const_of_deriv_eq_zero hdiff (fun T => (hd T).deriv) T₁ T₂
  exact this

/-- **MV-6.** Newton's formula is the leading order of MV-4: the forces
`Σ_{j≠i} G mᵢmⱼ (xⱼ − xᵢ)/|xⱼ − xᵢ|³` add up to zero term by term. -/
theorem newton_forces_cancel {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (x : Fin n → E3) :
    ∑ i, ∑ j, (if i = j then (0 : E3) else
      (G * m i * m j / gridDist (x j) (x i) ^ 3) • (x j - x i)) = 0 := by
  set K : Fin n → Fin n → E3 := fun i j => if i = j then (0 : E3) else
      (G * m i * m j / gridDist (x j) (x i) ^ 3) • (x j - x i) with hK
  have hanti : ∀ i j, K j i = -K i j := by
    intro i j
    simp only [hK]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, gridDist_comm (x i) (x j), ← smul_neg, neg_sub]
      congr 1
      ring
  have hsum : ∑ i, ∑ j, K i j = -∑ i, ∑ j, K i j := by
    calc ∑ i, ∑ j, K i j = ∑ j, ∑ i, K i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -K j i := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        exact hanti j i
      _ = -∑ j, ∑ i, K j i := by simp only [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, K i j = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hsum]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ## 4. Section 14, part 3: the body that comes apart with no light -/

/-- `q = (1 + s²/d²)^{−3/2}`, written as `1/(w √w)` with `w = 1 + s²/d²`. -/
noncomputable def qSplit (s d : ℝ) : ℝ :=
  1 / ((1 + s ^ 2 / d ^ 2) * Real.sqrt (1 + s ^ 2 / d ^ 2))

theorem qSplit_eq_rpow (s d : ℝ) :
    qSplit s d = (1 + s ^ 2 / d ^ 2) ^ (-(3 / 2 : ℝ)) := by
  have hw : 0 < 1 + s ^ 2 / d ^ 2 := by positivity
  unfold qSplit
  rw [Real.rpow_neg hw.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hw,
    Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

/-- **MV-7.** One body, the amount of energy `m₁`, at the origin; the other, `m₂`, at the distance
`d`, comes apart with no light into halves at `(d, ±s)`. At the same moment `T` the forces on the
halves from the body that did not change, at their present places, add up to `−Kq` along the line,
their parts across the line cancel, and that body is acted on by `+Kq`: `K = Gm₁m₂/d²`. The sum
is zero. -/
theorem split_forces (G m₁ m₂ d s : ℝ) (hd : 0 < d) :
    let K := G * m₁ * m₂ / d ^ 2
    let w := d ^ 2 + s ^ 2
    -- the parts along the line, of the forces on the two halves
    (-(G * m₁ * (m₂ / 2) * d / (w * Real.sqrt w)) - G * m₁ * (m₂ / 2) * d / (w * Real.sqrt w) =
        -(K * qSplit s d)) ∧
    -- the parts across the line cancel
    (-(G * m₁ * (m₂ / 2) * s / (w * Real.sqrt w)) + G * m₁ * (m₂ / 2) * s / (w * Real.sqrt w) = 0) ∧
    -- with the force on the body that did not change, at the same moment, the sum is zero
    (-(K * qSplit s d) + K * qSplit s d = 0) := by
  intro K w
  have hw : 0 < w := by positivity
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  refine ⟨?_, by ring, by ring⟩
  have hq : Real.sqrt (1 + s ^ 2 / d ^ 2) = Real.sqrt w / d := by
    rw [show 1 + s ^ 2 / d ^ 2 = w / d ^ 2 by simp only [w]; field_simp,
      Real.sqrt_div' _ (sq_nonneg d), Real.sqrt_sq hd.le]
  unfold qSplit
  rw [hq]
  simp only [K, w] at *
  field_simp
  ring

/-- **MV-8.** A force that waited for light: the body that did not change still feels `+K` from the
place where the other body was, while the halves feel `−Kq` at their present places. The momentum
of the bodies then changes at the rate `K(1 − q)`, which is positive for every `s ≠ 0`, with
nothing to hold the difference: the bodies hold all the momentum. -/
theorem waiting_force_breaks_momentum (G m₁ m₂ d s : ℝ) (hG : 0 < G) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hd : 0 < d) (hs : s ≠ 0) :
    let K := G * m₁ * m₂ / d ^ 2
    K + -(K * qSplit s d) = K * (1 - qSplit s d) ∧ qSplit s d < 1 ∧ 0 < K * (1 - qSplit s d) := by
  intro K
  have hK : 0 < K := by positivity
  have hw : 1 < 1 + s ^ 2 / d ^ 2 := by
    have : 0 < s ^ 2 / d ^ 2 := by positivity
    linarith
  have hsq : 1 < Real.sqrt (1 + s ^ 2 / d ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hq : qSplit s d < 1 := by
    unfold qSplit
    rw [div_lt_one (by positivity)]
    nlinarith
  refine ⟨by ring, hq, ?_⟩
  exact mul_pos hK (by linarith)

/-! ## 5. CS-A24: the frame of the calculation -/

/-- **MV-9.** A far observer moving at `−v` relative to the first reads the closed system's amount
of energy as one point mass moving at `v`, with momentum `γ𝓜_enc v` (premise 2, special relativity
where the two observers pass). With `𝓜_enc > 0` and `γ > 0` the momentum is zero only for
`v = 0`: one far frame, and only one, has zero momentum. -/
theorem zero_momentum_frame_unique (γ M : ℝ) (v : E3) (hγ : 0 < γ) (hM : 0 < M) :
    (γ * M) • v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact (smul_eq_zero.mp h).resolve_left (by positivity)
  · intro h; rw [h, smul_zero]

/-! ## Axioms -/

#print axioms sum_every_moment
#print axioms harmonic_every_moment
#print axioms gridDist_axis
#print axioms instant_sum_not_wave
#print axioms forces_sum_zero
#print axioms momentum_conserved
#print axioms newton_forces_cancel
#print axioms qSplit_eq_rpow
#print axioms split_forces
#print axioms waiting_force_breaks_momentum
#print axioms zero_momentum_frame_unique

end Proofs.FieldEquations
