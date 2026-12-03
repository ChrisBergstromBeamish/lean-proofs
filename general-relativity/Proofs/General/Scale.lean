import Mathlib
import Proofs.FieldEquations.SameClock
import Proofs.General.CausalBoundary

/-!
# B2, B3 and the bridge · General/Scale: the scale at each place

Module `Proofs.General.Scale` (LEAN-6A, Document 6, items B2 and B3 of the audit AUDIT-6-B, section
3, and the bridge between two places that the coordinator added on the author's request of
3 December 2026, msg_1229). Imports Mathlib, `Proofs.FieldEquations.SameClock`
(`clock_ratio_eq_fdr_integral`, SameClock:41, and `same_clock_iff_fdr_integral_zero`, SameClock:59;
through it `Proofs.FieldEquations.OneBody`, whose `ruler_from_two_integrals`, OB-4, is called) and
`Proofs.General.CausalBoundary` (CB-L1's `lengthOf_between`). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026): "Every lean proof must prove that it is general."

## The claims

* **B2, `faller_split`.** Special relativity at each place for every family of observers in free
  motion, with their shared time: for every velocity field `v` with `|v| < |C|` on any set of
  places of any real inner-product space, at every place
  `−C²dt² + |dx − v dt|² = −C²F (dt + v·dx/(C²F))² + dx·h dx`, `F = 1 − |v|²/C²`,
  `h = 1 + v v/(C²F)`, with `h v = v/F` (the ruler along the motion) and `h w = w` for `w ⟂ v`
  (the rulers across it); the time `T = t + w` is the time of the split exactly when
  `∇w = v/(C²F)`, and then `|∇w|² = (1 − F)/(C²F²)`. `det h = 1/F` in coordinates
  (`faller_rulers_det`, any number of distance coordinates).
* **B3, `free_amount_constant`.** For every clock rate of an arrangement that does not change in
  time, with the clock step on a path and the work step on it (a labelled UNTRACED hypothesis),
  the free body's `e = γ f` is the same at every point of the path.
* **The bridge, `bridge_between_two_places`** (the author, msg_1229 and msg_657, quoted in its
  docstring). Between any places `P` and `Q` joined by a path with a positive clock rate, with the
  one factor `Γ = f_P/f_Q = exp(−W/C²)`: (i) the clock rates are in the ratio `1/Γ`; (ii) the
  amounts of energy read are in the ratio `Γ`; (iii) for an observer in free motion let go at rest
  at `P`, its energy factor at `Q` is `Γ`, the square of its speed is `C²(1 − Γ⁻²)`, and the rulers of the split at
  `Q` have the factor `Γ` along the relative motion and none across it; (iv) `Γ(P, R) =
  Γ(P, Q)·Γ(Q, R)`; (v) clocks, amounts and rulers are unchanged exactly when `W = 0`. It proves
  nothing new: it calls SameClock:41 and :59, CB-L1, B2, B3 and OB-4.

S1 at a place (the ruler `1/f` from the two integrals of f · dr) is already proved:
`ruler_from_two_integrals_derived` and `ob4_hypotheses_from_conservation` (SR/FromConservation.lean);
no new proof of it is written here (G2).

## The class

Every real normed (B3) or inner-product (B2, the bridge) space of places: the three distance
coordinates of the documents are one instance, the specific case the author allows. Every velocity
field (B2); every clock rate of an arrangement that does not change in time, every acceleration
that holds an observer on a platform, every path (B3, the bridge). No body, centre, number of
bodies, chosen clock, power or region named by `L` is in a hypothesis; there is no difference
between inside and outside `L`.

## Premises, with their labels

* `fallerF`, `fallerH`, `fdrIntegral`, `bridgeFactor`: DEFINITION. `Setting`: DEFINITION.
* B2: mathematics. Its reading: the left side is a step read by observers in free motion that keep
  A's clock and flat grid (premise 4: HINT, "F12, FOLLOWS (PROSE ONLY)"), with special relativity at
  the place (IMPORT CS-P11, reduced by SR-L19 to its anchors); the right side gives the observer on
  a platform the clock rate `√F` and the rulers `h`.
* B3 and the bridge: the clock step `∇f = g/C²` (premise 3): HINT. **The work step** (`hwork`): the
  force does work on the free body's amount as it is at that moment, `d ln γ = −g·dℓ/C²`: UNTRACED
  (BASIC_PREMISE_AND_BRIDGE v0.9, A.3 and A.11; AUDIT-6-B, section 2.1, step a), carried as an
  explicit hypothesis until it is derived. Conservation `f · m = 𝓜`: DEFINITION (axiom A3, item 3).
  The release at rest at `P`, `γ(a) = 1`: DEFINITION. The energy factor of the speed at `Q`,
  `γ²(1 − |v|²/C²) = 1`: DERIVED in SR-1 (`ob4_hypotheses_from_conservation`) on SR-1's anchors; a
  hypothesis here. The reading of the bridge's rulers as `Q`'s ruler against the ruler carried from
  `P`: premise 4 read for `P` (HINT) and special relativity at `Q` (IMPORT CS-P11, reduced by SR-L19).
* Mathlib (mathematics): calculus, inner products, the matrix determinant lemma.

General relativity: no statement of it is a premise, and none is used or compared.

## What this module does not show

* The rulers at every place of an arrangement of N bodies (B4, `rulers_every_place`): which
  observers in free motion keep A's rulers at a place is not yet understood (AUDIT-6-B, the ALARM
  of section 2.1). B2 holds for every velocity field; it does not say that one family with A's flat
  grid exists for every arrangement.
* B3 and part (iii) of the bridge for an arrangement that changes in time (STUB-AT-ONCE); for such
  an arrangement, (i), (ii) and (iv) at each moment are CB-L1 (`length_between_observers`).
* The work step from axiom A3: it is a labelled hypothesis here.
-/

open Filter Topology

namespace Proofs.General.Scale

open Proofs.FieldEquations

/-! ## 1. B2: special relativity at each place, for every family of observers in free motion -/

section B2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The share `F = 1 − |v|²/C²` for the velocity `v`. A definition. -/
noncomputable def fallerF (C : ℝ) (v : E) : ℝ := 1 - ‖v‖ ^ 2 / C ^ 2

/-- The rulers of the split, `h ξ = ξ + (⟪v, ξ⟫/(C²F)) v`, that is `h = 1 + v v/(C²F)`. A
definition. -/
noncomputable def fallerH (C : ℝ) (v ξ : E) : E := ξ + (inner ℝ v ξ / (C ^ 2 * fallerF C v)) • v

/-- A step of B2, at one place: the split, the ruler along the motion and the rulers across it. -/
theorem faller_split_place {C : ℝ} (hC : C ≠ 0) (v : E) (hF : fallerF C v ≠ 0) :
    (∀ (τ : ℝ) (ξ : E), -(C ^ 2 * τ ^ 2) + ‖ξ - τ • v‖ ^ 2 =
        -(C ^ 2 * fallerF C v * (τ + inner ℝ v ξ / (C ^ 2 * fallerF C v)) ^ 2) +
          inner ℝ ξ (fallerH C v ξ)) ∧
      fallerH C v v = (fallerF C v)⁻¹ • v ∧
      ∀ w : E, inner ℝ v w = 0 → fallerH C v w = w := by
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero _ hC
  have hD : C ^ 2 - ‖v‖ ^ 2 ≠ 0 := by
    intro h0
    apply hF
    unfold fallerF
    rw [show ‖v‖ ^ 2 = C ^ 2 by linarith, div_self hC2, sub_self]
  have hFe : fallerF C v = (C ^ 2 - ‖v‖ ^ 2) / C ^ 2 := by
    unfold fallerF
    field_simp
  refine ⟨fun τ ξ => ?_, ?_, fun w hw => ?_⟩
  · unfold fallerH
    rw [norm_sub_sq_real, inner_add_right, inner_smul_right, inner_smul_right, norm_smul,
      real_inner_self_eq_norm_sq, real_inner_comm ξ v, Real.norm_eq_abs, mul_pow, sq_abs, hFe]
    field_simp
    ring
  · unfold fallerH
    rw [real_inner_self_eq_norm_sq]
    have hc : (1 : ℝ) + ‖v‖ ^ 2 / (C ^ 2 * fallerF C v) = (fallerF C v)⁻¹ := by
      rw [hFe]
      field_simp
      ring
    rw [← hc, add_smul, one_smul]
  · unfold fallerH
    rw [hw, zero_div, zero_smul, add_zero]

/-- A step of B2: the determinant of the rulers of the split, in coordinates (any number of
distance coordinates): `det(1 + v v/(C²F)) = 1/F`. -/
theorem faller_rulers_det {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ℝ} (hC : C ≠ 0)
    (v : ι → ℝ) (hF : 1 - v ⬝ᵥ v / C ^ 2 ≠ 0) :
    (1 + (C ^ 2 * (1 - v ⬝ᵥ v / C ^ 2))⁻¹ • Matrix.vecMulVec v v).det =
      (1 - v ⬝ᵥ v / C ^ 2)⁻¹ := by
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero _ hC
  have e : (C ^ 2 * (1 - v ⬝ᵥ v / C ^ 2))⁻¹ • Matrix.vecMulVec v v =
      Matrix.vecMulVec ((C ^ 2 * (1 - v ⬝ᵥ v / C ^ 2))⁻¹ • v) v := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_assoc]
  have hD : C ^ 2 - v ⬝ᵥ v ≠ 0 := by
    intro h0
    apply hF
    rw [show v ⬝ᵥ v = C ^ 2 by linarith, div_self hC2, sub_self]
  rw [e, Matrix.vecMulVec_eq (ι := Unit), Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, smul_eq_mul]
  rw [show (1 : ℝ) - v ⬝ᵥ v / C ^ 2 = (C ^ 2 - v ⬝ᵥ v) / C ^ 2 by field_simp]
  field_simp
  ring

/-- **B2. Special relativity at each place, for every family of observers in free motion, with
their shared time.**

For every real inner-product space `E` of places (the three distance coordinates of the documents
are one instance; any other number of them is another), every `C ≠ 0`, every set `U` of places and
every velocity field `v : E → E` with `|v| < |C|` on `U` (the velocity with which the observers in
free motion pass the observers on platforms; every family is covered), and every function `w` of
the place:

* at every place of `U`, `F = 1 − |v|²/C² > 0`, and for every step `(τ, ξ)` of the time and the
  grid of the observers in free motion,
  `−C²τ² + |ξ − τv|² = −C²F (τ + v·ξ/(C²F))² + ξ·hξ`, with `h = 1 + v v/(C²F)`;
  the ruler along the motion: `h v = v/F`; the rulers across it: `h w = w` for `w ⟂ v`;
* the time `T = t + w` is the time of the split, `dT = dt + v·dx/(C²F)`, at every moment and place
  of `U`, exactly when `∇w = v/(C²F)` at every place of `U`;
* and then `|∇w|² = (1 − F)/(C²F²)` at every place of `U`.

The determinant `det h = 1/F` is `faller_rulers_det` (coordinates). Labels: the identity and the
rest are mathematics (every velocity field). Its reading: the left side is the reading of a step by
observers in free motion that keep A's clock and flat grid (premise 4: HINT, "F12, FOLLOWS (PROSE
ONLY)"), with special relativity at the place (IMPORT CS-P11, reduced by SR-L19 to its anchors);
the right side gives the observer on a platform the clock rate `√F` and the rulers `h`. -/
theorem faller_split {C : ℝ} (hC : C ≠ 0) (U : Set E) (v : E → E)
    (hv : ∀ x ∈ U, ‖v x‖ ^ 2 < C ^ 2) (w : E → ℝ) :
    (∀ x ∈ U, 0 < fallerF C (v x) ∧
      (∀ (τ : ℝ) (ξ : E), -(C ^ 2 * τ ^ 2) + ‖ξ - τ • v x‖ ^ 2 =
        -(C ^ 2 * fallerF C (v x) * (τ + inner ℝ (v x) ξ / (C ^ 2 * fallerF C (v x))) ^ 2) +
          inner ℝ ξ (fallerH C (v x) ξ)) ∧
      fallerH C (v x) (v x) = (fallerF C (v x))⁻¹ • v x ∧
      ∀ u : E, inner ℝ (v x) u = 0 → fallerH C (v x) u = u) ∧
    ((∀ x ∈ U, ∀ t : ℝ, HasFDerivAt (fun p : ℝ × E => p.1 + w p.2)
        (ContinuousLinearMap.fst ℝ ℝ E + ((C ^ 2 * fallerF C (v x))⁻¹ •
          innerSL ℝ (v x)).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x)) ↔
      ∀ x ∈ U, HasFDerivAt w ((C ^ 2 * fallerF C (v x))⁻¹ • innerSL ℝ (v x)) x) ∧
    ∀ x ∈ U, ‖(C ^ 2 * fallerF C (v x))⁻¹ • v x‖ ^ 2 =
      (1 - fallerF C (v x)) / (C ^ 2 * fallerF C (v x) ^ 2) := by
  have hC2 : 0 < C ^ 2 := by positivity
  have hFpos : ∀ x ∈ U, 0 < fallerF C (v x) := by
    intro x hx
    unfold fallerF
    have := hv x hx
    have : ‖v x‖ ^ 2 / C ^ 2 < 1 := (div_lt_one hC2).mpr this
    linarith
  refine ⟨fun x hx => ⟨hFpos x hx, faller_split_place hC (v x) (hFpos x hx).ne'⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hT x hx
    have h1 := (hT x hx 0).comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)
    have h2 := h1.sub_const (0 : ℝ)
    have e1 : ((fun p : ℝ × E => p.1 + w p.2) ∘ fun y => ((0 : ℝ), y)) = fun y => 0 + w y := by
      funext y
      rfl
    rw [e1] at h2
    have e2 : (fun y => 0 + w y - 0) = w := by
      funext y
      ring
    rw [e2] at h2
    convert h2 using 1
    ext u
    simp
  · intro hw x hx t
    exact (hasFDerivAt_fst).add ((hw x hx).comp (t, x) hasFDerivAt_snd)
  · intro x hx
    have hF := (hFpos x hx).ne'
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    unfold fallerF at hF ⊢
    field_simp
    ring

end B2

/-! ## 2. B3: the amount of energy of a free body is constant along its path, in a still
arrangement -/

/-- A step of B3 (mathematics): if `φ′ = φ k` and `γ′ = −γ k` along `[a, b]`, then `γ φ` is the
same at every point of `[a, b]`. -/
theorem product_constant (φ γ k : ℝ → ℝ) (a b : ℝ)
    (hφ : ∀ s ∈ Set.uIcc a b, HasDerivAt φ (φ s * k s) s)
    (hγ : ∀ s ∈ Set.uIcc a b, HasDerivAt γ (-(γ s * k s)) s) :
    ∀ s ∈ Set.uIcc a b, γ s * φ s = γ a * φ a := by
  intro s hs
  have hsub : Set.uIcc a s ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc_left hs
  have hd : ∀ y ∈ Set.uIcc a s, HasDerivAt (fun y => γ y * φ y) 0 y := by
    intro y hy
    have h := (hγ y (hsub hy)).mul (hφ y (hsub hy))
    convert h using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hi
  linarith

/-- **B3. A free body's amount of energy in A's units, `e = γ f`, is constant along its path in
an arrangement that does not change in time.**

For every real normed space `E` of places, every `C`, every clock rate `f` of the place alone (the
arrangement does not change in time), every acceleration `g` that holds an observer on a platform,
and every path `x` with velocity `x′` on `[a, b]` (any parameter, for instance the time the
observers in free motion share):

* `hstep`: the clock step `∇f = g/C²` at the places of the path: HINT (premise 3;
  `ClockStepOn`, ConservationGeneral.lean:124);
* `hf`: the clock rate is not zero on the path: mathematics;
* `hwork`, **the work step**: the energy factor `γ` of the free body, as the observer on a platform
  at its place reads it, changes along the path by the work of the force on the amount as it is at
  that moment, `d ln γ = −g·dℓ/C²` with the step `g·dℓ = g(dx)/f` of the clock step:
  UNTRACED (BASIC_PREMISE_AND_BRIDGE v0.9, A.3 and A.11; AUDIT-6-B, section 2.1, step a). It is
  carried here as an explicit hypothesis until it is derived.

Then `γ f` is the same at every point of the path: `γ(s) f(x(s)) = γ(a) f(x(a))`. Class: every
still clock, every path, every arrangement (none is named), any number of distance coordinates. -/
theorem free_amount_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ℝ)
    (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E) (γ : ℝ → ℝ) (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / C ^ 2) • g (x s)) (x s))
    (hf : ∀ s ∈ Set.uIcc a b, f (x s) ≠ 0)
    (hwork : ∀ s ∈ Set.uIcc a b,
      HasDerivAt γ (-(γ s * (g (x s) (x' s) / (C ^ 2 * f (x s))))) s) :
    ∀ s ∈ Set.uIcc a b, γ s * f (x s) = γ a * f (x a) := by
  have hφ : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun s => f (x s))
      (f (x s) * (g (x s) (x' s) / (C ^ 2 * f (x s)))) s := by
    intro s hs
    have h := (hstep s hs).comp_hasDerivAt s (hx s hs)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    refine h.congr_deriv ?_
    have := hf s hs
    by_cases hC : C = 0
    · simp [hC]
    · field_simp
  exact product_constant (fun s => f (x s)) γ (fun s => g (x s) (x' s) / (C ^ 2 * f (x s))) a b
    hφ hwork

/-! ## 3. The bridge between two places: clocks, amounts and rulers from the integral of f · dr -/

section Bridge

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.CausalBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The integral of f · dr along the path `x` from `x a` to `x b`, per unit of `C²`:
`∫ g(x′)/(C² f) ds = ∫ g·dℓ / C²` with `dℓ = dr/f` (SameClock's integrand). A definition. -/
noncomputable def fdrIntegral (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (a b : ℝ) : ℝ :=
  ∫ s in a..b, g (x s) (x' s) / (C ^ 2 * f (x s))

/-- The one factor between the places `P` and `Q`: `Γ(P, Q) = f_P / f_Q`. A definition. -/
noncomputable def bridgeFactor (f : E → ℝ) (P Q : E) : ℝ := f P / f Q

/-- **The bridge between two places** (the author's request of 3 December 2026).

The author (3 December 2026, msg_1229): "I feel like we need to make the proof that shows how the
curvature of two points derived from f dot dr lets us calculate the change in rulers, mass and
scale. This was intuitive to me, but maybe not to the agents."

The author (26 November 2026, msg_657): "The bridge is f dot dr and the energy required to go from
one frame of reference to another."

For every real inner-product space `E` of places, every setting `S`, every clock rate `f` and amount
`m` of an arrangement that does not change in time, every acceleration `g` that holds an observer
on a platform, and every path `x` from the place `P = x a` to the place `Q = x b` with the clock
step on it (`hstep`, premise 3: HINT), a positive clock rate (`hpos`) and a continuous integrand
(`hk`) (mathematics), and conservation at `P` and `Q`, `f · m = 𝓜` (`hmP`, `hmQ`: DEFINITION,
axiom A3 item 3); with `W/C² = ∫ g·dℓ/C²` the integral of f · dr from `P` to `Q` per unit of `C²`
(`fdrIntegral`) and the one factor `Γ = f_P/f_Q`:

* `Γ = exp(−W/C²)` (the sign derived from `clock_ratio_eq_fdr_integral`, SameClock:41:
  `ln(f_Q/f_P) = W/C²`);
* (i) the clock rates are in the ratio `f_Q/f_P = 1/Γ`;
* (ii) the amounts of energy read, `m = 𝓜/f`, are in the ratio `m_Q/m_P = Γ` (CB-L1's
  `lengthOf_between`);
* (iv) `Γ(P, R) = Γ(P, Q) · Γ(Q, R)` for every place `R`;
* (v) the clocks are unchanged exactly when `W = 0`, and so are the amounts;
* (iii) for every observer in free motion let go at rest at `P` (`γ(a) = 1`: DEFINITION of the
  release) and moving along the path, on which **the work step** holds (`hwork`: UNTRACED; B3's
  labelled hypothesis, BASIC_PREMISE_AND_BRIDGE v0.9 A.3 and A.11), and whose energy factor at `Q`
  is that of its speed `|v_Q|` there (`γ(b)²(1 − |v_Q|²/C²) = 1`; DERIVED in SR-1 as `hγv`,
  `ob4_hypotheses_from_conservation`, on SR-1's anchors; a hypothesis here): its energy factor at
  `Q` is `γ_Q = Γ` (B3, `free_amount_constant`, and OB-4, `ruler_from_two_integrals`, with `P`'s
  clock as the unit); its speed is `|v_Q|² = C²(1 − Γ⁻²)`; the rulers of the split at `Q` (B2,
  `faller_split_place`) have the factor `Γ` along the relative motion, `h v_Q = Γ² v_Q`, and are
  unchanged across it; and the rulers are unchanged exactly when `W = 0` (`v_Q = 0`, and then
  `h = 1`).

The reading of (iii): `h` compares the ruler of the observer on a platform at `Q` with the ruler
that the observer in free motion carries from `P` (premise 4 read for `P`: HINT, "F12, FOLLOWS
(PROSE ONLY)"; special relativity at `Q`: IMPORT CS-P11, reduced by SR-L19 to its anchors).

Class: every space of places, every clock rate and amount of an arrangement that does not change in
time (none is named), every path with a positive clock rate, every place `R`. For an arrangement
that changes in time, (i), (ii) and (iv) at each moment are CB-L1 (`length_between_observers`);
(iii) at every moment waits on B3 at every moment (STUB-AT-ONCE). -/
theorem bridge_between_two_places (S : Setting) (f m : E → ℝ) (g : E → E →L[ℝ] ℝ)
    (x x' : ℝ → E) (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / S.c ^ 2) • g (x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (x s))
    (hk : ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (x s))) (Set.uIcc a b))
    (hmP : f (x a) * m (x a) = S.M) (hmQ : f (x b) * m (x b) = S.M) :
    bridgeFactor f (x a) (x b) = Real.exp (-fdrIntegral S.c f g x x' a b) ∧
      f (x b) / f (x a) = (bridgeFactor f (x a) (x b))⁻¹ ∧
      m (x b) / m (x a) = bridgeFactor f (x a) (x b) ∧
      (∀ R : E, bridgeFactor f (x a) R = bridgeFactor f (x a) (x b) * bridgeFactor f (x b) R) ∧
      (fdrIntegral S.c f g x x' a b = 0 ↔ f (x b) = f (x a)) ∧
      (fdrIntegral S.c f g x x' a b = 0 ↔ m (x b) = m (x a)) ∧
      ∀ (γ : ℝ → ℝ) (vQ : E), γ a = 1 →
        (∀ s ∈ Set.uIcc a b,
          HasDerivAt γ (-(γ s * (g (x s) (x' s) / (S.c ^ 2 * f (x s))))) s) →
        γ b ^ 2 * (1 - ‖vQ‖ ^ 2 / S.c ^ 2) = 1 →
        γ b = bridgeFactor f (x a) (x b) ∧
          ‖vQ‖ ^ 2 = S.c ^ 2 * (1 - (bridgeFactor f (x a) (x b))⁻¹ ^ 2) ∧
          fallerH S.c vQ vQ = bridgeFactor f (x a) (x b) ^ 2 • vQ ∧
          (∀ w : E, inner ℝ vQ w = 0 → fallerH S.c vQ w = w) ∧
          (fdrIntegral S.c f g x x' a b = 0 ↔ vQ = 0) ∧
          (vQ = 0 → ∀ ξ : E, fallerH S.c vQ ξ = ξ) := by
  have hP := hpos a Set.left_mem_uIcc
  have hQ := hpos b Set.right_mem_uIcc
  have hc := S.hc
  have hstep' : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s => f (x s)) (g (x s) (x' s) / S.c ^ 2) s := by
    intro s hs
    have h := (hstep s hs).comp_hasDerivAt s (hx s hs)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h.congr_deriv (by ring)
  have hlog := clock_ratio_eq_fdr_integral (fun s => f (x s)) (fun s => g (x s) (x' s))
    S.c a b hstep' hpos hk
  set I := fdrIntegral S.c f g x x' a b with hI
  have hratio : f (x b) / f (x a) = Real.exp I := by
    rw [hI, fdrIntegral, ← hlog, Real.exp_log (div_pos hQ hP)]
  have hΓ : bridgeFactor f (x a) (x b) = Real.exp (-I) := by
    unfold bridgeFactor
    rw [Real.exp_neg, ← hratio, inv_div]
  have hi : f (x b) / f (x a) = (bridgeFactor f (x a) (x b))⁻¹ := by
    rw [hΓ, hratio, Real.exp_neg, inv_inv]
  -- (ii), through CB-L1
  have hmPne : m (x a) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hmP
    exact S.hM.ne' hmP.symm
  have key : m (x b) = m (x a) * Real.exp (-I) := by
    have hL := (lengthOf_between S hmP hmQ hratio).1
    have hcoef : 2 * S.G / S.c ^ 2 ≠ 0 := by
      have := S.hG
      positivity
    have e1 : lengthOf S (m (x b)) = (2 * S.G / S.c ^ 2) * m (x b) := by
      unfold lengthOf
      ring
    have e2 : lengthOf S (m (x a)) * Real.exp (-I) =
        (2 * S.G / S.c ^ 2) * (m (x a) * Real.exp (-I)) := by
      unfold lengthOf
      ring
    exact mul_left_cancel₀ hcoef (e1.symm.trans (hL.trans e2))
  have hii : m (x b) / m (x a) = bridgeFactor f (x a) (x b) := by
    rw [key, mul_div_cancel_left₀ _ hmPne, hΓ]
  -- (v) for the clocks, SameClock:59
  have hvc : I = 0 ↔ f (x b) = f (x a) := by
    rw [eq_comm (a := f (x b))]
    exact (same_clock_iff_fdr_integral_zero (fun s => f (x s)) (fun s => g (x s) (x' s))
      S.c a b hstep' hpos hk).symm
  have hvm : I = 0 ↔ m (x b) = m (x a) := by
    rw [key]
    constructor
    · intro h0
      rw [h0, neg_zero, Real.exp_zero, mul_one]
    · intro h1
      have h2 : Real.exp (-I) = 1 := by
        have := mul_left_cancel₀ hmPne (h1.trans (mul_one _).symm)
        exact this
      have := Real.exp_eq_one_iff (-I) |>.mp h2
      linarith
  refine ⟨hΓ, hi, hii, fun R => ?_, hvc, hvm, ?_⟩
  · unfold bridgeFactor
    rw [div_mul_div_comm, mul_comm (f (x b)) (f R), mul_div_mul_right _ _ hQ.ne']
  · intro γ vQ hγ0 hwork hγv
    -- B3 along the path
    have hB3 := free_amount_constant S.c f g x x' γ a b hx hstep (fun s hs => (hpos s hs).ne')
      hwork b Set.right_mem_uIcc
    rw [hγ0, one_mul] at hB3
    have hcount : γ b * (f (x b) / f (x a)) = 1 := by
      rw [← mul_div_assoc, hB3, div_self hP.ne']
    -- OB-4 at `Q`, with `P`'s clock as the unit
    have hOB := ruler_from_two_integrals S.c S.hc (fun _ => f (x b) / f (x a)) (fun _ => γ b)
      (fun _ => ‖vQ‖) (fun _ => γ b) 0 (fun _ _ => div_pos hQ hP) (fun _ _ => hcount)
      (fun _ _ => hγv) (fun _ _ => rfl) 1 one_pos
    obtain ⟨hγQ, hspeed, -, -⟩ := hOB
    have hγΓ : γ b = bridgeFactor f (x a) (x b) := by
      rw [hγQ, one_div, hi, inv_inv]
    have hspeed' : ‖vQ‖ ^ 2 = S.c ^ 2 * (1 - (bridgeFactor f (x a) (x b))⁻¹ ^ 2) := by
      rw [hspeed, hi]
    -- B2 at `Q`
    have hF : fallerF S.c vQ ≠ 0 := by
      intro h0
      unfold fallerF at h0
      rw [h0, mul_zero] at hγv
      exact zero_ne_one hγv
    obtain ⟨-, halong, hacross⟩ := faller_split_place hc.ne' vQ hF
    have hFinv : (fallerF S.c vQ)⁻¹ = bridgeFactor f (x a) (x b) ^ 2 := by
      rw [← hγΓ]
      unfold fallerF
      exact inv_eq_of_mul_eq_one_left hγv
    refine ⟨hγΓ, hspeed', by rw [halong, hFinv], hacross, ?_, fun h0 ξ => ?_⟩
    · rw [hvc]
      have hvn : vQ = 0 ↔ ‖vQ‖ ^ 2 = 0 := by
        rw [sq_eq_zero_iff, norm_eq_zero]
      rw [hvn, hspeed]
      have hc2 : S.c ^ 2 ≠ 0 := pow_ne_zero _ hc.ne'
      have hq : 0 < f (x b) / f (x a) := div_pos hQ hP
      constructor
      · intro h1
        rw [h1, div_self hP.ne']
        ring
      · intro h1
        have h2 : (f (x b) / f (x a)) ^ 2 = 1 := by
          have := (mul_eq_zero.mp h1).resolve_left hc2
          linarith
        have h3 : f (x b) / f (x a) = 1 := by
          have h4 : (f (x b) / f (x a) - 1) * (f (x b) / f (x a) + 1) = 0 := by
            linear_combination h2
          rcases mul_eq_zero.mp h4 with h5 | h5
          · linarith
          · linarith
        rw [div_eq_one_iff_eq hP.ne'] at h3
        exact h3
    · rw [h0]
      unfold fallerH
      simp

end Bridge

end Proofs.General.Scale

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.Scale.faller_split_place
#print axioms Proofs.General.Scale.faller_rulers_det
#print axioms Proofs.General.Scale.faller_split
#print axioms Proofs.General.Scale.product_constant
#print axioms Proofs.General.Scale.free_amount_constant
#print axioms Proofs.General.Scale.bridge_between_two_places
