import Mathlib
import Proofs.HiddenStaticConstant.Basic
import Proofs.HiddenStaticConstant.FunctionPutBack
import Proofs.HiddenStaticConstant.Schwarzschild

/-!
# PROOF-2 · AgreementIsNotConfirmation

Why the agreement outside one body at rest is not a confirmation.

Module `Proofs.HiddenStaticConstant.AgreementIsNotConfirmation` (PROOF-2, piece 6). Imports
Mathlib, `Proofs.HiddenStaticConstant.Basic`, `Proofs.HiddenStaticConstant.FunctionPutBack`
(for `hasDerivAt_fdrClock` and `tendsto_fdrClock`) and `Proofs.HiddenStaticConstant.Schwarzschild`
(for `schwF`, the comparison side's clock).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

One body at rest, outside `L`. Its count `M` is the complete count (`Setting.M`): every energy
inside the closed surface, its gravitational self-binding and every other potential energy
included, each once. In Schwarzschild's solution the same symbol is its one constant `M`.

The comparison side (the paper's Section 7): `schwN = √F` (part 10), `schwB = 1/N` (part 7),
and `schwGHold = c² N'/(N B)`, equation (39), the acceleration that holds a frame at rest.

* T5.1 `schwarzschild_holding_acceleration_carries_function`: in the solution, with its one
  constant `M`, the frame held at `r` has `g_hold = G (M/N) / r²`: the law with the count that
  frame reads.
* T5.2 `schwarzschild_violates_static_constant`: at every `r > L` the solution's frames do not
  hold the static constant in their law: `G M / r² < g_hold`.
* T5.3 `exterior_agreement_is_the_function`: the solution satisfies the f · dr premises with the
  function (no field equation among them), equals `√(1 − L/r)` with `B = 1/f`, and fails the
  constant's law.
* T5.4 `curvature_parts_and_invariant`: the four parts of the curvature and the invariant
  `12 L²/r⁶` from `F = 1 − L/r` alone.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-- Section 7, part 10: `N = √F` (comparison side). -/
noncomputable def schwN (S : Setting) (r : ℝ) : ℝ := Real.sqrt (schwF S r)

/-- Section 7, part 7: `B = 1/N` (comparison side). -/
noncomputable def schwB (S : Setting) (r : ℝ) : ℝ := 1 / schwN S r

/-- Section 7, (39): the acceleration that holds a frame at rest, `c² N' / (N B)` (comparison
side). -/
noncomputable def schwGHold (S : Setting) (r : ℝ) : ℝ :=
  S.c ^ 2 * deriv (schwN S) r / (schwN S r * schwB S r)

/-- The four parts of the curvature in terms of the squared clock rate `F`, with the ruler
`dℓ = dr/f` (the file's section 10, step 6: `r' = f`, `r'' = F'/2`): `C_r = F''/2`,
`C_θ = F'/(2r)`, `K_rθ = −F'/(2r)`, `K_θφ = (1 − F)/r²`. Definitions. -/
noncomputable def curvCr (F : ℝ → ℝ) (r : ℝ) : ℝ := deriv (deriv F) r / 2
noncomputable def curvCθ (F : ℝ → ℝ) (r : ℝ) : ℝ := deriv F r / (2 * r)
noncomputable def curvKrθ (F : ℝ → ℝ) (r : ℝ) : ℝ := -(deriv F r) / (2 * r)
noncomputable def curvKθφ (F : ℝ → ℝ) (r : ℝ) : ℝ := (1 - F r) / r ^ 2
/-- The invariant `4 (C_r² + 2 C_θ² + 2 K_rθ² + K_θφ²)`. -/
noncomputable def curvInvariant (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * (curvCr F r ^ 2 + 2 * curvCθ F r ^ 2 + 2 * curvKrθ F r ^ 2 + curvKθφ F r ^ 2)

theorem schwN_eq (S : Setting) : schwN S = fdrClock S := rfl

theorem schwN_pos (S : Setting) (r : ℝ) (hr : S.L < r) : 0 < schwN S r := by
  have hr0 : 0 < r := (L_pos S).trans hr
  apply Real.sqrt_pos.mpr
  unfold schwF; rw [sub_pos, div_lt_one hr0]; exact hr

theorem schwN_mul_schwB (S : Setting) (r : ℝ) (hr : S.L < r) : schwN S r * schwB S r = 1 := by
  have := (schwN_pos S r hr).ne'
  unfold schwB; field_simp

/-- T5.1. In Schwarzschild's solution, with its one constant `M`, the frame held at `r` has the
gravitational acceleration `G (M/N) / r²`: Newton's law with the count that frame reads. -/
theorem schwarzschild_holding_acceleration_carries_function (S : Setting) (r : ℝ)
    (hr : S.L < r) : schwGHold S r = S.G * countRead S (schwN S) r / r ^ 2 := by
  have hN := (schwN_pos S r hr).ne'
  have hc := S.hc.ne'
  have hd : deriv (schwN S) r = S.L / r ^ 2 / (2 * Real.sqrt (1 - S.L / r)) := by
    rw [schwN_eq]; exact (hasDerivAt_fdrClock S r hr).deriv
  unfold schwGHold
  rw [schwN_mul_schwB S r hr, hd]
  have hN' : Real.sqrt (1 - S.L / r) = schwN S r := rfl
  rw [hN']
  simp only [countRead, Setting.L]
  field_simp

/-- T5.2. At every `r > L`, the solution's frames do not hold the static constant in their law:
`G M / r² < g_hold`. -/
theorem schwarzschild_violates_static_constant (S : Setting) (r : ℝ) (hr : S.L < r) :
    S.G * staticConstant S r / r ^ 2 < schwGHold S r := by
  have hL := L_pos S
  have hr0 : 0 < r := hL.trans hr
  have hNp := schwN_pos S r hr
  have hN1 : schwN S r < 1 := by
    unfold schwN schwF
    rw [Real.sqrt_lt' one_pos]
    have : 0 < S.L / r := div_pos hL hr0
    linarith
  rw [schwarzschild_holding_acceleration_carries_function S r hr]
  unfold staticConstant countRead
  have hM := S.hM
  have hG := S.hG
  have h1 : S.M < S.M / schwN S r := by
    rw [lt_div_iff₀ hNp]; nlinarith
  have h2 : S.G * S.M < S.G * (S.M / schwN S r) := mul_lt_mul_of_pos_left h1 hG
  exact div_lt_div_of_pos_right h2 (by positivity)

/-- T5.3. The solution satisfies E2's premises with the function — the clock step with the
ruler, the law with the count the frame reads, the far normalization; no field equation is among
them — so it is E2's unique solution, `√(1 − L/r)` with `B = 1/f`; and it fails the constant's
law. -/
theorem exterior_agreement_is_the_function (S : Setting) :
    ClockStep S (schwN S) (schwGHold S) S.L ∧
    LawOfGravity S (countRead S (schwN S)) (schwGHold S) S.L ∧
    FarNormalized (schwN S) ∧
    (∀ r, S.L < r → schwN S r = fdrClock S r ∧ schwB S r = 1 / fdrClock S r) ∧
    ¬ LawOfGravity S (staticConstant S) (schwGHold S) S.L := by
  have hL := L_pos S
  refine ⟨?_, fun r hr => schwarzschild_holding_acceleration_carries_function S r hr,
    by rw [schwN_eq]; exact tendsto_fdrClock S, fun r _ => ⟨rfl, rfl⟩, ?_⟩
  · intro r hr
    have hd := hasDerivAt_fdrClock S r hr
    rw [← schwN_eq] at hd
    convert hd using 1
    unfold schwGHold
    rw [schwN_mul_schwB S r hr, hd.deriv]
    have hc := S.hc.ne'
    field_simp
  · intro h
    have h2L : S.L < 2 * S.L := by linarith
    have := schwarzschild_violates_static_constant S (2 * S.L) h2L
    rw [← h (2 * S.L) h2L] at this
    exact lt_irrefl _ this

/-- T5.4. The four parts of the curvature and the invariant, from `F = 1 − L/r` alone. -/
theorem curvature_parts_and_invariant (S : Setting) (r : ℝ) (hr : 0 < r) :
    curvCr (schwF S) r = -S.L / r ^ 3 ∧ curvCθ (schwF S) r = S.L / (2 * r ^ 3) ∧
    curvKrθ (schwF S) r = -S.L / (2 * r ^ 3) ∧ curvKθφ (schwF S) r = S.L / r ^ 3 ∧
    curvInvariant (schwF S) r = 12 * S.L ^ 2 / r ^ 6 := by
  have hd1 : ∀ x, x ≠ 0 → deriv (schwF S) x = S.L / x ^ 2 := fun x hx =>
    (hasDerivAt_one_sub_div S.L x hx).deriv
  have hev : deriv (schwF S) =ᶠ[𝓝 r] fun x => S.L / x ^ 2 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using hd1 x (ne_of_gt hx)
  have hd2 : HasDerivAt (fun x => S.L / x ^ 2) (-2 * S.L / r ^ 3) r := by
    have h := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul S.L
    convert h using 1
    · funext x; simp [div_eq_mul_inv]
    · field_simp; ring
  have hdd : deriv (deriv (schwF S)) r = -2 * S.L / r ^ 3 := by
    rw [hev.deriv_eq, hd2.deriv]
  have hr0 := hr.ne'
  have hCr : curvCr (schwF S) r = -S.L / r ^ 3 := by
    unfold curvCr; rw [hdd]; ring
  have hCt : curvCθ (schwF S) r = S.L / (2 * r ^ 3) := by
    unfold curvCθ; rw [hd1 r hr0]; field_simp
  have hKrt : curvKrθ (schwF S) r = -S.L / (2 * r ^ 3) := by
    unfold curvKrθ; rw [hd1 r hr0]; field_simp
  have hKtp : curvKθφ (schwF S) r = S.L / r ^ 3 := by
    unfold curvKθφ schwF; field_simp; ring
  refine ⟨hCr, hCt, hKrt, hKtp, ?_⟩
  unfold curvInvariant
  rw [hCr, hCt, hKrt, hKtp]
  field_simp
  ring

/-! ## Axioms -/

#print axioms schwN_eq
#print axioms schwN_pos
#print axioms schwN_mul_schwB
#print axioms schwarzschild_holding_acceleration_carries_function
#print axioms schwarzschild_violates_static_constant
#print axioms exterior_agreement_is_the_function
#print axioms curvature_parts_and_invariant

end Proofs.KnownFalse.HiddenStaticConstant
