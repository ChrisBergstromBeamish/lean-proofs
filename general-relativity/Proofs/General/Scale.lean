import Mathlib
import Proofs.FieldEquations.SameClock
import Proofs.General.CausalBoundary

/-!
# B2, B3 and the bridge · General/Scale: the scale at each place

Module `Proofs.General.Scale` (LEAN-6A, Document 6, items B2 and B3 of the audit AUDIT-6-B, section
3, and the bridge between two places that the coordinator added on the author's request of
3 December 2026, msg_1229; extended by LEAN-6C on 3 December 2026 with the corrections of the
review REV-9 and the joined rods of RULERS_FROM_CYCLES). Imports Mathlib,
`Proofs.FieldEquations.SameClock` (`clock_ratio_eq_fdr_integral`, SameClock:47, and
`same_clock_iff_fdr_integral_zero`, SameClock:65) and `Proofs.General.CausalBoundary` (CB-L1's
`lengthOf_between`). Part (iii) of the bridge, now for every starting energy factor, is carried by
B3 and B2 alone; OB-4 (`ruler_from_two_integrals`, OneBody.lean) is its instance at `P = A` and is
no longer called.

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
* **B3, `free_amount_constant`.** For every clock rate that does not change in time (a function of
  the place alone), with the clock step on a path and the work step on it, the free body's
  `e = γ f` is the same at every point of the path. With the clock step, the work step is
  `d(γ f) = 0` along the path, and B3 integrates it. The work step is DERIVED from A3.1 and A3.2
  for an arrangement every part of which is still (T1, `free_amount_constant_from_conservation`,
  `Proofs\General\Motion.lean`).
* **The bridge, `bridge_between_two_places`** (the author, msg_1229 and msg_657, quoted in its
  docstring). Between any places `P` and `Q` joined by a path with a positive clock rate, with the
  one factor `Γ = f_P/f_Q = exp(−W/C²)`: (i) the clock rates are in the ratio `1/Γ`; (ii) the
  amounts of energy read are in the ratio `Γ`; (iv) `Γ(P, R) = Γ(P, Q)·Γ(Q, R)`; (v) clocks and
  amounts are unchanged exactly when `W = 0`; (iii) for an observer in free motion with any energy
  factor `γ_P` at `P`, its energy factor at `Q` is `γ_Q = γ_P·Γ`, the square of its speed there is
  `C²(1 − (γ_P Γ)⁻²)`, the rulers of the split at `Q` have the factor `γ_P Γ` along the relative
  motion and none across it, and they are unchanged exactly when the observer is at rest at `Q`.
  It calls SameClock:47 and :65, CB-L1, B2 and B3, and adds the tie between them.
* **`bridge_between_two_places_at_rest`**: the bridge for the observer let go at rest at `P`, the
  instance `γ_P = 1` (`P`'s own units): `γ_Q = Γ`, `|v_Q|² = C²(1 − Γ⁻²)`, the factor `Γ` along the
  motion and none across it, and the rulers are unchanged exactly when `W = 0`. Its hypotheses can
  all hold only where `W ≤ 0` (a conjunct of it).
* **The joined rods, `joined_rods_from_bridge`** (RULERS_FROM_CYCLES, section 2). For every clock
  rate `f > 0`, every reference value `f_P > 0` and every field of velocities of observers in free
  motion whose carried rods are one flat grid, whose speed is the bridge's, `|v|² = C²(1 − Γ⁻²)`
  with `Γ = f_P/f`, and which has a time shared with the observers on platforms (`∇w = v/(C²F)`,
  the condition of B2, written out as a hypothesis): the rods of the observers on platforms are
  `h = 1 + (Γ² − 1) n n`, `n` the direction of the motion (`Γ` along the motion, unchanged across
  it), by B2. For the family along the force the shared time exists exactly where `|∇F_P|` is the
  same along every clock surface (LAW_DERIVATION, D0-R): round arrangements meet it; for an
  arbitrary distribution it is a further relation on the clock rates. Added by LEAN-6E after
  REV-10: `joined_rods_inverse`, the inverse of the joined rods is `joinedRods (f/f_P) n`, so
  `h⁻¹(n, n) = (f/f_P)²`, and `h⁻¹(n, n) = f²` with the observer at infinite distance as the
  reference (`joined_rods_inverse_reference_A`); `joined_rods_needs_f_le`, the speed of the
  bridge holds only where `f ≤ f_P`; `joined_rods_member`, for every function `ω` with a
  derivative, the family along `∇ω` meets every hypothesis (its force is along `∇|∇ω|`).
* **RC-2, `joined_rods_scale_free`** (RULERS_FROM_CYCLES, sections 3 and 6, steps 4 and 5). The
  joined rods are the same when every clock and the reference value are multiplied by one factor
  `N > 0`; and the map `β² Γ² n n + β (1 − n n)` of them is of the joined form along the same
  direction `n`, for some factor, exactly when `β = 1`, wherever a direction across `n` exists
  (every space of two or more distance coordinates: `exists_across`); in every space of three or
  more distance coordinates, of the joined form along any direction exactly when `β = 1`
  (`beta_removed_every_direction`).

S1 at a place (the ruler `1/f` from the two integrals of f · dr) is already proved:
`ruler_from_two_integrals_derived` and `ob4_hypotheses_from_conservation` (SR/FromConservation.lean);
no new proof of it is written here (G2).

## The class

Every real normed (B3) or inner-product (B2, the bridge, the joined rods) space of places: the
three distance coordinates of the documents are one instance, the specific case the author allows.
Every velocity field (B2, the joined rods); every clock rate that does not change in time (a
function of the place alone), every acceleration that holds an observer on a platform, every path
(B3, the bridge). The statements ask only that the clock rate is a function of the place; the work
step that B3 and part (iii) of the bridge carry is derived for an arrangement every part of which
is still: every entry other than the free body's keeps its value in A's units at the order of its
rest amount (premise P6 of the clock-step derivation; "at every moment": STUB-AT-ONCE). A clock
rate that does not change in time while parts of the arrangement move (a body that turns, a steady
current of energy) is not enough for that derivation (REV-9, section 6). No body, centre, number
of bodies, chosen clock, power or region named by `L` is in a hypothesis;
there is no difference between inside and outside `L`.

## Premises, with their labels

* `fallerF`, `fallerH`, `fdrIntegral`, `bridgeFactor`, `joinedRods`, `betaRods`: DEFINITION.
  `Setting`: DEFINITION.
* B2: mathematics. Its reading: the left side is a step read by observers in free motion that keep
  A's clock and flat grid (premise 4: HINT, "F12, FOLLOWS (PROSE ONLY)"), with special relativity at
  the place (IMPORT CS-P11, reduced by SR-L19 to its anchors); the right side gives the observer on
  a platform the clock rate `√F` and the rulers `h`. The joined rods read B2 the same way, for the
  family whose speed is the bridge's.
* B3 and the bridge: the clock step `∇f = g/C²` (premise 3): DERIVED from A3.1 and A3.2
  (CLOCKSTEP_DERIVATION, CS-H; `clockStep_from_conservation`, `Proofs\General\Clock.lean`), with
  `g = f·w`, `w` the work per unit rest amount that the observer on the platform reads; no ruler
  enters (for any real normed space of places, at a moment and place:
  `balance_iff_clockStep_anySpace`, the same file). **The work step** (`hwork`),
  `d ln γ = −g(dx)/(C² f) = −w(dx)/C²` along the path: DERIVED from A3.1 and
  A3.2 (BRIDGE_PROOF D1, D2; T1 `free_amount_constant_from_conservation`,
  `Proofs\General\Motion.lean`), with the clock step, for an arrangement every part of which is
  still: every entry other than the free body's keeps its value in A's units at the order of its
  rest amount (premise P6 of the clock-step derivation; "at every moment": STUB-AT-ONCE). It stays
  a hypothesis of the statements here (Motion.lean imports this module;
  `free_amount_constant_derived` and `bridge_between_two_places_derived` there call these
  statements with it discharged). With the
  clock step it is `d(γ f) = 0` along the path (REV-9, scratch C4: the balance of the free body's
  entry and `hwork` are equivalent). Conservation `f · m = 𝓜`: DEFINITION (axiom A3, item 3). The
  energy factor `γ(a)` at `P`: DEFINITION of the factor; the release at rest, `γ(a) = 1`:
  DEFINITION (`P`'s own units). The energy factor of the speed at `Q`, `γ²(1 − |v|²/C²) = 1`:
  DERIVED in SR-1 (`ob4_hypotheses_from_conservation`) on SR-1's anchors; a hypothesis here. The
  reading of the bridge's rulers: either `Q`'s ruler against the ruler carried from `P` (premise 4
  read for `P`: HINT; special relativity at `Q`: IMPORT CS-P11, reduced by SR-L19), or the carrier's
  own rods (own units SA-4: DEFINITION; BRIDGE_PROOF T4), which needs no premise 4. The statements
  are the same under either reading; which reading the documents use is the controller's choice.
* Mathlib (mathematics): calculus, inner products, the matrix determinant lemma, orthogonal
  complements.

General relativity: no statement of it is a premise, and none is used or compared.

## What this module does not show

* The rulers at every place of an arrangement of N bodies (B4): the rods of the observers on
  platforms follow from f · dr through the bridge (`bridge_between_two_places`) for every family of
  observers in free motion with the bridge's speed and a time shared with the platforms
  (`joined_rods_from_bridge`: `h = 1 + (Γ² − 1) n n` along the family's motion `n`); which family
  carries one flat grid at a place, for an arbitrary distribution, is not yet understood
  (RULERS_FROM_CYCLES section 7, item 1; CHECK-DERIV section 5). At the centre of a body:
  The author (3 December 2026, msg_1227): "You can make a note that we have a manuscript in the works to explain this. We'll release the manuscript in the next 10 days."
* B3 and part (iii) of the bridge for an arrangement whose parts move (STUB-AT-ONCE); for an
  arrangement that changes in time, (i), (ii) and (iv) at each moment are CB-L1
  (`length_between_observers`).
* The work step from axiom A3 inside this module: it is a hypothesis here and is derived in
  `Proofs\General\Motion.lean` (T1), which imports this module.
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

/-- **B3. A free body's amount of energy in A's units, `e = γ f`, is constant along its path
where the clock rate does not change in time.**

For every real normed space `E` of places, every `C`, every clock rate `f` of the place alone (the
clock rate does not change in time), every acceleration `g` that holds an observer on a platform,
and every path `x` with velocity `x′` on `[a, b]` (any parameter, for instance the time the
observers in free motion share):

* `hstep`: the clock step `∇f = g/C²` at the places of the path: DERIVED from A3.1 and A3.2
  (CLOCKSTEP_DERIVATION, CS-H; `clockStep_from_conservation`, `Proofs\General\Clock.lean`), with
  `g = f·w`, `w` the work per unit rest amount that the observer on the platform reads; no ruler
  enters (`ClockStepOn`, ConservationGeneral.lean:131);
* `hf`: the clock rate is not zero on the path: mathematics;
* `hwork`, **the work step**: the energy factor `γ` of the free body, as the observer on a platform
  at its place reads it, changes along the path by `d ln γ = −g(dx)/(C² f) = −w(dx)/C²`: DERIVED
  from A3.1 and A3.2 (BRIDGE_PROOF D1, D2; T1
  `free_amount_constant_from_conservation`, `Proofs\General\Motion.lean`), with the clock step, for
  an arrangement every part of which is still: every entry other than the free body's keeps its
  value in A's units at the order of its rest amount (premise P6 of the clock-step derivation; "at
  every moment": STUB-AT-ONCE). `free_amount_constant_derived` (Motion.lean) is this theorem with
  `hwork` discharged by T1.

Then `γ f` is the same at every point of the path: `γ(s) f(x(s)) = γ(a) f(x(a))`. With the clock
step, `hwork` is `d(γ f) = 0` along the path; B3 integrates it (REV-9, scratch C4: the balance of
the free body's entry and `hwork` are equivalent). Class: every clock rate of the place alone, every
path, every arrangement (none is named), any number of distance coordinates. -/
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

/-! ## 3. The bridge between any places: clocks, amounts and rulers from the integral of f · dr -/

section Bridge

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.CausalBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The integral of f · dr along the path `x` from `x a` to `x b`, per unit of `C²`:
`∫ g(x′)/(C² f) ds`, which with `g = f·w` (`clockStep_from_conservation`) is `∫ w(x′)/C² ds`, `w`
the work per unit rest amount that the observers on platforms read (SameClock's integrand; no ruler
enters). A definition. -/
noncomputable def fdrIntegral (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (a b : ℝ) : ℝ :=
  ∫ s in a..b, g (x s) (x' s) / (C ^ 2 * f (x s))

/-- The one factor between the places `P` and `Q`: `Γ(P, Q) = f_P / f_Q`. A definition. -/
noncomputable def bridgeFactor (f : E → ℝ) (P Q : E) : ℝ := f P / f Q

/-- **The bridge between any places `P` and `Q`** (the author's request of 3 December 2026).

The author (3 December 2026): "I feel like we need to make the proof that shows how the curvature of two points derived from f dot dr lets us calculate the change in rulers, mass and scale. This was intuitive to me, but maybe not to the agents."

The author (26 November 2026): "The bridge is f dot dr and the energy required to go from one frame of reference to another."

For every real inner-product space `E` of places, every setting `S`, every clock rate `f` and amount
`m` of the place alone (the clock rate does not change in time), every acceleration `g` that holds
an observer on a platform, and every path `x` from the place `P = x a` to the place `Q = x b` with
the clock step on it (`hstep`: DERIVED from A3.1 and A3.2, CLOCKSTEP_DERIVATION, CS-H;
`clockStep_from_conservation`, `Proofs\General\Clock.lean`; with `g = f·w`, `w` the work per unit
rest amount that the observer on the platform reads; no ruler enters), a positive clock rate
(`hpos`) and a continuous integrand (`hk`) (mathematics), and conservation at `P` and `Q`,
`f · m = 𝓜` (`hmP`, `hmQ`: DEFINITION, axiom A3 item 3); with
`W/C² = ∫ g(x′)/(C² f) ds = ∫ w(x′)/C² ds` (`fdrIntegral`), `W` the integral of f · dr from `P` to
`Q`, and the one factor `Γ = f_P/f_Q`:

* `Γ = exp(−W/C²)` (the sign derived from `clock_ratio_eq_fdr_integral`, SameClock:47:
  `ln(f_Q/f_P) = W/C²`);
* (i) the clock rates are in the ratio `f_Q/f_P = 1/Γ`;
* (ii) the amounts of energy read, `m = 𝓜/f`, are in the ratio `m_Q/m_P = Γ` (CB-L1's
  `lengthOf_between`);
* (iv) `Γ(P, R) = Γ(P, Q) · Γ(Q, R)` for every place `R`;
* (v) the clocks are unchanged exactly when `W = 0`, and so are the amounts;
* (iii) for every observer in free motion with any energy factor `γ_P = γ(a)` at `P` (DEFINITION
  of the factor: the energy that the observer on the platform reads, per unit of its rest energy),
  moving along the path, on which **the work step** holds (`hwork`: DERIVED from A3.1 and A3.2,
  BRIDGE_PROOF D1, D2; T1 `free_amount_constant_from_conservation`, `Proofs\General\Motion.lean`;
  with the clock step, for an arrangement every part of which is still: every entry other than the
  free body's keeps its value in A's units at the order of its rest amount, premise P6 of the
  clock-step derivation; "at every moment": STUB-AT-ONCE), and whose energy factor at `Q` is that
  of its speed `|v_Q|` there (`γ(b)²(1 − |v_Q|²/C²) = 1`; DERIVED in SR-1 as `hγv`,
  `ob4_hypotheses_from_conservation`, on SR-1's anchors; a hypothesis here): its energy factor at
  `Q` is `γ_Q = γ_P · Γ` (B3, `free_amount_constant`); its speed is
  `|v_Q|² = C²(1 − (γ_P Γ)⁻²)`; the rulers of the split at `Q` (B2, `faller_split_place`) have the
  factor `γ_P Γ` along the relative motion, `h v_Q = (γ_P Γ)² v_Q`, and are unchanged across it; the
  observer is at rest at `Q` exactly when `(γ_P Γ)² = 1`; and the rulers are unchanged exactly when
  it is at rest at `Q`. This part has members where `W > 0` too (every start with `γ_P ≥ 1/Γ`;
  REV-9, scratch C3; that membership is not a statement of this module).

The release at rest at `P` is the instance `γ_P = 1` (`P`'s own units):
`bridge_between_two_places_at_rest`, with `γ_Q = Γ`, `|v_Q|² = C²(1 − Γ⁻²)`, and the rulers
unchanged exactly when `W = 0`. Its hypotheses can all hold only where `W ≤ 0`: let go at rest at
`P`, on a path where the work step holds, the observer reaches only places whose clock rate is not
higher than `P`'s; for `W > 0` it has no member, and the form above covers those paths.

The reading of (iii)'s rulers: either `h` compares the ruler of the observer on a platform at `Q`
with the ruler that the observer in free motion carries from `P` (premise 4 read for `P`: HINT,
"F12, FOLLOWS (PROSE ONLY)"; special relativity at `Q`: IMPORT CS-P11, reduced by SR-L19 to its
anchors), or the inner product of `E` at `Q` is the carrier's own rods (own units SA-4: DEFINITION;
BRIDGE_PROOF T4), which needs no premise 4. The statement is the same under either reading; the
choice of reading is the controller's.

Class: every space of places, every clock rate and amount of the place alone (none is named), every
path with a velocity at each point, a positive clock rate and a continuous integrand, every place
`R`, every starting energy factor. Conjuncts (0), (i), (ii), (iv), (v) need only that the clock rate
does not change in time; for an arrangement that changes in time they hold at each moment by CB-L1
(`length_between_observers`). Part (iii) needs the work step, which is derived for an arrangement
every part of which is still; at every moment it waits on B3 at every moment (STUB-AT-ONCE). -/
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
      ∀ (γ : ℝ → ℝ) (vQ : E),
        (∀ s ∈ Set.uIcc a b,
          HasDerivAt γ (-(γ s * (g (x s) (x' s) / (S.c ^ 2 * f (x s))))) s) →
        γ b ^ 2 * (1 - ‖vQ‖ ^ 2 / S.c ^ 2) = 1 →
        γ b = γ a * bridgeFactor f (x a) (x b) ∧
          ‖vQ‖ ^ 2 = S.c ^ 2 * (1 - (γ a * bridgeFactor f (x a) (x b))⁻¹ ^ 2) ∧
          fallerH S.c vQ vQ = (γ a * bridgeFactor f (x a) (x b)) ^ 2 • vQ ∧
          (∀ w : E, inner ℝ vQ w = 0 → fallerH S.c vQ w = w) ∧
          (vQ = 0 ↔ (γ a * bridgeFactor f (x a) (x b)) ^ 2 = 1) ∧
          ((∀ ξ : E, fallerH S.c vQ ξ = ξ) ↔ vQ = 0) := by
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
  -- (v) for the clocks, SameClock:65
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
  · intro γ vQ hwork hγv
    -- B3 along the path: `γ_Q f_Q = γ_P f_P`
    have hB3 := free_amount_constant S.c f g x x' γ a b hx hstep (fun s hs => (hpos s hs).ne')
      hwork b Set.right_mem_uIcc
    have hγb : γ b = γ a * bridgeFactor f (x a) (x b) := by
      unfold bridgeFactor
      field_simp
      linarith [hB3]
    have hc2 : S.c ^ 2 ≠ 0 := pow_ne_zero _ hc.ne'
    -- B2 at `Q`
    have hF : fallerF S.c vQ ≠ 0 := by
      intro h0
      unfold fallerF at h0
      rw [h0, mul_zero] at hγv
      exact zero_ne_one hγv
    have hFinv : (fallerF S.c vQ)⁻¹ = γ b ^ 2 := by
      unfold fallerF
      exact inv_eq_of_mul_eq_one_left hγv
    obtain ⟨-, halong, hacross⟩ := faller_split_place hc.ne' vQ hF
    have hspeed : ‖vQ‖ ^ 2 = S.c ^ 2 * (1 - (γ a * bridgeFactor f (x a) (x b))⁻¹ ^ 2) := by
      rw [← hγb]
      have hF2 : fallerF S.c vQ = (γ b)⁻¹ ^ 2 := by rw [inv_pow, ← hFinv, inv_inv]
      unfold fallerF at hF2
      have e : ‖vQ‖ ^ 2 = S.c ^ 2 * (1 - (1 - ‖vQ‖ ^ 2 / S.c ^ 2)) := by
        field_simp
        ring
      rw [e, hF2]
    have hrest : vQ = 0 ↔ (γ a * bridgeFactor f (x a) (x b)) ^ 2 = 1 := by
      rw [← hγb]
      constructor
      · intro h0
        rw [h0, norm_zero] at hγv
        simpa using hγv
      · intro h1
        have h2 : ‖vQ‖ ^ 2 = 0 := by
          rw [hspeed, ← hγb, inv_pow, h1, inv_one, sub_self, mul_zero]
        rwa [sq_eq_zero_iff, norm_eq_zero] at h2
    refine ⟨hγb, hspeed, by rw [halong, hFinv, hγb], hacross, hrest, ?_⟩
    constructor
    · intro hid
      by_contra hv
      have e := hid vQ
      rw [halong, hFinv, hγb] at e
      have e2 : ((γ a * bridgeFactor f (x a) (x b)) ^ 2 - 1) • vQ = 0 := by
        rw [sub_smul, e, one_smul, sub_self]
      have e3 : (γ a * bridgeFactor f (x a) (x b)) ^ 2 - 1 = 0 :=
        (smul_eq_zero.mp e2).resolve_right hv
      exact hv (hrest.mpr (by linarith))
    · intro h0 ξ
      rw [h0]
      unfold fallerH
      simp

/-- **The bridge for the observer let go at rest at `P`: the instance `γ_P = 1` of
`bridge_between_two_places`** (`P`'s own units; the release at rest, `γ(a) = 1`: DEFINITION).

The hypotheses and conjuncts (0), (i), (ii), (iv), (v) of the bridge, and (iii) for every observer
in free motion let go at rest at `P`, on a path where the work step holds (labels as in the
bridge: DERIVED from A3.1 and A3.2 by T1, `free_amount_constant_from_conservation`, for an
arrangement every part of which is still), whose energy factor at `Q` is that of its speed there:

* `γ_Q = Γ`; `|v_Q|² = C²(1 − Γ⁻²)`; the rulers of the split at `Q` have the factor `Γ` along the
  relative motion, `h v_Q = Γ² v_Q`, and are unchanged across it;
* `W = 0` exactly when `v_Q = 0`;
* the rulers are unchanged, `h = 1`, exactly when `W = 0` (REV-9, R9-13: both directions);
* `W ≤ 0`: (iii) at rest has members only where `W ≤ 0`. Let go at rest at `P`, on a path where the
  work step holds, the observer reaches only places whose clock rate is not higher than `P`'s; for
  `W > 0` its hypotheses cannot all hold (REV-9, scratch C2). The bridge's form for every starting
  energy factor covers those paths.

Every conclusion of the bridge's earlier statement (with the release at rest written in it) is a
conjunct here, or follows from one (`v_Q = 0 → h = 1` from the last two). Class: as the bridge. -/
theorem bridge_between_two_places_at_rest (S : Setting) (f m : E → ℝ) (g : E → E →L[ℝ] ℝ)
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
          ((∀ ξ : E, fallerH S.c vQ ξ = ξ) ↔ fdrIntegral S.c f g x x' a b = 0) ∧
          fdrIntegral S.c f g x x' a b ≤ 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ :=
    bridge_between_two_places S f m g x x' a b hx hstep hpos hk hmP hmQ
  refine ⟨h0, h1, h2, h3, h4, h5, fun γ vQ hγ0 hwork hγv => ?_⟩
  obtain ⟨hγb, hspeed, halong, hacross, hrest, hrul⟩ := h6 γ vQ hwork hγv
  rw [hγ0, one_mul] at hγb hspeed halong hrest
  have hΓpos : 0 < bridgeFactor f (x a) (x b) := by rw [h0]; exact Real.exp_pos _
  -- `v_Q = 0` exactly when `W = 0`
  have hWv : fdrIntegral S.c f g x x' a b = 0 ↔ vQ = 0 := by
    rw [hrest]
    constructor
    · intro hW
      rw [h0, hW, neg_zero, Real.exp_zero, one_pow]
    · intro h1'
      have hΓ1 : bridgeFactor f (x a) (x b) = 1 := by
        have h4' : (bridgeFactor f (x a) (x b) - 1) * (bridgeFactor f (x a) (x b) + 1) = 0 := by
          linear_combination h1'
        rcases mul_eq_zero.mp h4' with h5' | h5'
        · linarith
        · linarith
      rw [h0] at hΓ1
      have := Real.exp_eq_one_iff _ |>.mp hΓ1
      linarith
  -- `W ≤ 0`: the speed squared is not negative, so `Γ ≥ 1`
  have hWle : fdrIntegral S.c f g x x' a b ≤ 0 := by
    have hc2 : 0 < S.c ^ 2 := by have := S.hc; positivity
    have k1 : 0 ≤ S.c ^ 2 * (1 - (bridgeFactor f (x a) (x b))⁻¹ ^ 2) := by
      rw [← hspeed]; positivity
    have k2 : (bridgeFactor f (x a) (x b))⁻¹ ^ 2 ≤ 1 := by
      have := (mul_nonneg_iff_of_pos_left hc2).mp k1
      linarith
    have k0 : 0 < (bridgeFactor f (x a) (x b))⁻¹ := inv_pos.mpr hΓpos
    have k3 : (bridgeFactor f (x a) (x b))⁻¹ ≤ 1 := by nlinarith
    have k4 : 1 ≤ bridgeFactor f (x a) (x b) := by
      have := mul_le_mul_of_nonneg_left k3 hΓpos.le
      rwa [mul_inv_cancel₀ hΓpos.ne', mul_one] at this
    rw [h0] at k4
    have k5 : Real.exp 0 ≤ Real.exp (-fdrIntegral S.c f g x x' a b) := by
      rw [Real.exp_zero]; exact k4
    have := Real.exp_le_exp.mp k5
    linarith
  exact ⟨hγb, hspeed, halong, hacross, hWv, hrul.trans hWv.symm, hWle⟩

end Bridge

/-! ## 4. The joined rods: the rods of the observers on platforms, from the bridge with B2 -/

section JoinedRods

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The joined rods with the factor `Γ` along the unit direction `n`:
`h ξ = ξ + (Γ² − 1)⟪n, ξ⟫ n`, that is `h = 1 + (Γ² − 1) n n`. A definition. -/
noncomputable def joinedRods (Γ : ℝ) (n ξ : E) : E := ξ + ((Γ ^ 2 - 1) * inner ℝ n ξ) • n

/-- The map `β² h_∥ + β h_⊥` of the joined rods (RULERS_FROM_CYCLES, step 3, the β-family), with
`h_∥ = Γ² n n` and `h_⊥ = 1 − n n`: `ξ ↦ β²Γ²⟪n, ξ⟫ n + β (ξ − ⟪n, ξ⟫ n)`. A definition. -/
noncomputable def betaRods (β Γ : ℝ) (n ξ : E) : E :=
  (β ^ 2 * Γ ^ 2 * inner ℝ n ξ) • n + β • (ξ - inner ℝ n ξ • n)

/-- **The joined rods from the bridge** (RULERS_FROM_CYCLES, section 2; the bridge's speed with
B2, `faller_split`).

For every real inner-product space `E` of places (its inner product: the one flat grid of the rods
that the observers in free motion carry; premise 4 for the free observers: HINT, as B2's reading),
every `C ≠ 0`, every set `U` of places, every clock rate `f` positive on `U`, every reference value
`f_P > 0` (any observer's clock rate; no reference is chosen), read as the family's energy factor
in A's units, `γ·f`, the same for every member (the clock rate of the place where its members are
at rest, if they pass one; with the bridge for every starting energy factor, any value); the speed
`hv` can hold only where `f ≤ f_P` (`joined_rods_needs_f_le`), so the family's grid holds no place
where `f > f_P`; every field `v` of velocities of
observers in free motion whose speed is the bridge's, `|v|² = C²(1 − Γ⁻²)` with `Γ = f_P/f` at every
place of `U` (`hv`; the bridge, `bridge_between_two_places_at_rest`: the speed of an observer let go
at rest where the clock rate is `f_P`), in any direction (not only along the force), (for every
function `ω` the family along `∇ω` is a member, `joined_rods_member`; its force is along
`∇|∇ω|`) and every function `w` of the place with

* `hw`, **the time the family shares with the observers on platforms**: `∇w = v/(C²F)` at every
  place of `U`, written exactly as `faller_split` writes its condition (B2: the time `T = t + w` is
  the time of the split exactly when this holds). The rods `h` below are the rods of one flat grid
  only for a family that has such a time; the hypothesis is never dropped.

Then at every place of `U`:

* the clock share of the observer on a platform in the family's time is `F = Γ⁻² > 0`;
* the split of B2 holds: `−C²τ² + |ξ − τv|² = −C²F (τ + v·ξ/(C²F))² + ξ·hξ`;
* `T = t + w` is the shared time of the split, `dT = dt + v·dx/(C²F)`, at every moment and place of
  `U`, and `|∇w|² = (1 − F)/(C²F²)`;
* the rods of the observers on platforms are `h = 1 + (Γ² − 1) n n` for `n` the direction of the
  motion (every unit `n` with `v = |v| n`; where `v = 0`, `Γ = 1` and `h = 1` for every `n`):
  the factor `Γ` along the motion (`h v = Γ² v`) and none across it (`h u = u` for `u ⟂ v`).

So the joined rods depend only on the clock ratio `f/f_P` and on `n`.

**The condition `hw`, for the family along the force** (LAW_DERIVATION, D0-R, its script law5 (c)):
with `v` along `∇F_P`, `F_P = f²/f_P²`, the curl of `v/(C²F)` is
`−(φ/|∇F_P|²) ∇|∇F_P| × ∇F_P`, zero exactly where `∇|∇F_P|` is parallel to `∇F_P`, that is where
`|∇F_P|` is the same along every clock surface. Round arrangements meet it. For an arbitrary
distribution it is a further relation on the clock rates, which the conservation laws and the law on
file do not give (LAW_DERIVATION, D0-R). That equivalence is not stated in this module: its
"exactly when" needs a function with a given gradient on the set (a Poincaré lemma), which the
library does not have in that form.

Labels: B2 and the algebra: mathematics; the speed: the bridge (its labels); `hw`: the class (a
family with a shared time; mathematics as a condition); the reading: premise 4 (HINT) and special
relativity at the place (IMPORT CS-P11, reduced by SR-L19). Class: every space of places, every
clock rate, every reference value, every field of velocities with the bridge's speed and a shared
time, every set of places; no body, centre, number of bodies or region named by `L` is in a
hypothesis (there is no difference between inside and outside `L`). -/
theorem joined_rods_from_bridge {C : ℝ} (hC : C ≠ 0) (U : Set E) (f : E → ℝ) (fP : ℝ)
    (hf : ∀ y ∈ U, 0 < f y) (hfP : 0 < fP) (v : E → E)
    (hv : ∀ y ∈ U, ‖v y‖ ^ 2 = C ^ 2 * (1 - (fP / f y)⁻¹ ^ 2)) (w : E → ℝ)
    (hw : ∀ y ∈ U, HasFDerivAt w ((C ^ 2 * fallerF C (v y))⁻¹ • innerSL ℝ (v y)) y) :
    ∀ y ∈ U, 0 < fallerF C (v y) ∧ fallerF C (v y) = (fP / f y)⁻¹ ^ 2 ∧
      (∀ (τ : ℝ) (ξ : E), -(C ^ 2 * τ ^ 2) + ‖ξ - τ • v y‖ ^ 2 =
        -(C ^ 2 * fallerF C (v y) * (τ + inner ℝ (v y) ξ / (C ^ 2 * fallerF C (v y))) ^ 2) +
          inner ℝ ξ (fallerH C (v y) ξ)) ∧
      (∀ t : ℝ, HasFDerivAt (fun p : ℝ × E => p.1 + w p.2)
        (ContinuousLinearMap.fst ℝ ℝ E + ((C ^ 2 * fallerF C (v y))⁻¹ •
          innerSL ℝ (v y)).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, y)) ∧
      ‖(C ^ 2 * fallerF C (v y))⁻¹ • v y‖ ^ 2 =
        (1 - fallerF C (v y)) / (C ^ 2 * fallerF C (v y) ^ 2) ∧
      fallerH C (v y) (v y) = (fP / f y) ^ 2 • v y ∧
      (∀ u : E, inner ℝ (v y) u = 0 → fallerH C (v y) u = u) ∧
      ∀ n : E, ‖n‖ = 1 → v y = ‖v y‖ • n → ∀ ξ : E,
        fallerH C (v y) ξ = joinedRods (fP / f y) n ξ := by
  have hC2 : 0 < C ^ 2 := by positivity
  have hlt : ∀ y ∈ U, ‖v y‖ ^ 2 < C ^ 2 := by
    intro y hy
    rw [hv y hy]
    have : 0 < (fP / f y)⁻¹ ^ 2 := by have := hf y hy; positivity
    nlinarith
  obtain ⟨hsplit, htime, hgrad⟩ := faller_split hC U v hlt w
  have hT := htime.mpr hw
  intro y hy
  have hfy := hf y hy
  have hΓ : 0 < fP / f y := div_pos hfP hfy
  obtain ⟨hFpos, hspl, halong, hacross⟩ := hsplit y hy
  have hF : fallerF C (v y) = (fP / f y)⁻¹ ^ 2 := by
    unfold fallerF
    rw [hv y hy]
    field_simp
    ring
  have hFinv : (fallerF C (v y))⁻¹ = (fP / f y) ^ 2 := by
    rw [hF, inv_pow, inv_inv]
  refine ⟨hFpos, hF, hspl, hT y hy, hgrad y hy, by rw [halong, hFinv], hacross,
    fun n hn hvn ξ => ?_⟩
  -- `h ξ = ξ + (⟪v, ξ⟫/(C²F)) v` with `v = |v| n` and `|v|²/(C²F) = Γ² − 1`
  have hk : ‖v y‖ ^ 2 / (C ^ 2 * fallerF C (v y)) = (fP / f y) ^ 2 - 1 := by
    rw [hv y hy, hF]
    have : (fP / f y)⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp
  unfold fallerH joinedRods
  set F := fallerF C (v y) with hFdef
  congr 1
  have e1 : inner ℝ (v y) ξ = ‖v y‖ * inner ℝ n ξ := by
    conv_lhs => rw [hvn]
    rw [real_inner_smul_left]
  rw [e1]
  conv_lhs => arg 2; rw [hvn]
  rw [smul_smul, ← hk]
  congr 1
  ring

/-- A step of `joined_rods_inverse` (REV-10, R10-13; added by LEAN-6E, 3 December 2026): for every
`Γ ≠ 0` and every unit direction `n`, the joined rods of `Γ` and of `Γ⁻¹` are inverse to each other,
and the joined rods of `Γ⁻¹` have the value `Γ⁻²` on `n`. Mathematics (algebra). Class: every
space, every `Γ ≠ 0`, every unit direction, every vector. -/
theorem joinedRods_inverse (Γ : ℝ) (hΓ : Γ ≠ 0) (n : E) (hn : ‖n‖ = 1) (ξ : E) :
    joinedRods Γ n (joinedRods Γ⁻¹ n ξ) = ξ ∧ joinedRods Γ⁻¹ n (joinedRods Γ n ξ) = ξ ∧
      inner ℝ n (joinedRods Γ⁻¹ n n) = Γ⁻¹ ^ 2 := by
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have key : ∀ A B : ℝ, A * B = 1 → joinedRods A n (joinedRods B n ξ) = ξ := by
    intro A B hAB
    unfold joinedRods
    rw [inner_add_right, real_inner_smul_right, hnn, add_assoc, ← add_smul]
    have h2 : A ^ 2 * B ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
    have : (B ^ 2 - 1) * inner ℝ n ξ + (A ^ 2 - 1) * (inner ℝ n ξ + (B ^ 2 - 1) * inner ℝ n ξ * 1)
        = 0 := by
      linear_combination (inner ℝ n ξ) * h2
    rw [this, zero_smul, add_zero]
  refine ⟨key Γ Γ⁻¹ (mul_inv_cancel₀ hΓ), key Γ⁻¹ Γ (inv_mul_cancel₀ hΓ), ?_⟩
  unfold joinedRods
  rw [inner_add_right, real_inner_smul_right, hnn]
  ring

/-- **The inverse of the joined rods** (REV-10, R10-13; added by LEAN-6E, 3 December 2026). Under
the hypotheses of `joined_rods_from_bridge`, with their labels (`hf`, `hfP`, `C ≠ 0` mathematics;
`hv` the bridge's speed, the bridge's labels; `hw` the class, a family with a time shared with the
platforms), at every place `y` of `U` and for every unit direction `n` of the family's motion
(`v y = |v y| n`): the rods of the observers on platforms, `h = joinedRods (f_P/f) n`, have the
inverse `joinedRods (f/f_P) n` (`h ∘ joinedRods (f/f_P) n` and `joinedRods (f/f_P) n ∘ h` are the
identity), and `h⁻¹(n, n) = (f/f_P)²`. With the observer at infinite distance as the reference
(`f_P = 1`, A's units: a conversion to one observer's units) this is `h⁻¹(n, n) = f²`
(`joined_rods_inverse_reference_A`): for the family moving along the force, the condition for
reading `g` as the accelerometer reading laid on the grid's ruler along the force. Class: every
space of places, every clock rate, every reference value, every family with the bridge's speed and
a shared time, every place of `U`; no body, centre, number of bodies or region is named. -/
theorem joined_rods_inverse {C : ℝ} (hC : C ≠ 0) (U : Set E) (f : E → ℝ) (fP : ℝ)
    (hf : ∀ y ∈ U, 0 < f y) (hfP : 0 < fP) (v : E → E)
    (hv : ∀ y ∈ U, ‖v y‖ ^ 2 = C ^ 2 * (1 - (fP / f y)⁻¹ ^ 2)) (w : E → ℝ)
    (hw : ∀ y ∈ U, HasFDerivAt w ((C ^ 2 * fallerF C (v y))⁻¹ • innerSL ℝ (v y)) y)
    (y : E) (hy : y ∈ U) (n : E) (hn : ‖n‖ = 1) (hvn : v y = ‖v y‖ • n) :
    (∀ ξ : E, fallerH C (v y) (joinedRods (f y / fP) n ξ) = ξ) ∧
      (∀ ξ : E, joinedRods (f y / fP) n (fallerH C (v y) ξ) = ξ) ∧
      inner ℝ n (joinedRods (f y / fP) n n) = (f y / fP) ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, hrods⟩ := joined_rods_from_bridge hC U f fP hf hfP v hv w hw y hy
  have hΓ : fP / f y ≠ 0 := (div_pos hfP (hf y hy)).ne'
  have hinv : (fP / f y)⁻¹ = f y / fP := inv_div fP (f y)
  have k := fun ξ => joinedRods_inverse (fP / f y) hΓ n hn ξ
  refine ⟨fun ξ => ?_, fun ξ => ?_, ?_⟩
  · rw [hrods n hn hvn]
    have := (k ξ).1
    rwa [hinv] at this
  · rw [hrods n hn hvn]
    have := (k ξ).2.1
    rwa [hinv] at this
  · have := (k n).2.2
    rwa [hinv] at this

/-- **With the observer at infinite distance as the reference, `h⁻¹(n, n) = f²`** (REV-10,
R10-13; added by LEAN-6E, 3 December 2026). The instance `f_P = 1` (A's units: a conversion to one
observer's units) of `joined_rods_inverse`: under the hypotheses of `joined_rods_from_bridge` with
`f_P = 1`, with their labels, at every place of `U` and for the unit direction `n` of the family's
motion, the rods of the observers on platforms have the inverse `joinedRods f n`
(`h ∘ joinedRods f n` is the identity, the first conjunct; the other side, `joinedRods f n ∘ h`, is
the second conjunct of `joined_rods_inverse` at `f_P = 1`), and its value on `n` is `f²`. For the
family moving along
the force, this is the condition `h⁻¹(n, n) = f²` for reading `g` as the accelerometer reading laid
on the grid's ruler along the force. Class: as `joined_rods_inverse`. -/
theorem joined_rods_inverse_reference_A {C : ℝ} (hC : C ≠ 0) (U : Set E) (f : E → ℝ)
    (hf : ∀ y ∈ U, 0 < f y) (v : E → E)
    (hv : ∀ y ∈ U, ‖v y‖ ^ 2 = C ^ 2 * (1 - (1 / f y)⁻¹ ^ 2)) (w : E → ℝ)
    (hw : ∀ y ∈ U, HasFDerivAt w ((C ^ 2 * fallerF C (v y))⁻¹ • innerSL ℝ (v y)) y)
    (y : E) (hy : y ∈ U) (n : E) (hn : ‖n‖ = 1) (hvn : v y = ‖v y‖ • n) :
    (∀ ξ : E, fallerH C (v y) (joinedRods (f y) n ξ) = ξ) ∧
      inner ℝ n (joinedRods (f y) n n) = f y ^ 2 := by
  obtain ⟨h1, -, h3⟩ := joined_rods_inverse hC U f 1 hf one_pos v hv w hw y hy n hn hvn
  have e : f y / 1 = f y := div_one (f y)
  rw [e] at h1 h3
  exact ⟨h1, h3⟩

omit [InnerProductSpace ℝ E] in
/-- **The hypotheses of `joined_rods_from_bridge` hold only where `f ≤ f_P`** (REV-10, R10-14 (a);
added by LEAN-6E, 3 December 2026; CHECK-DERIV L-5). For every `C ≠ 0`, every set `U`, every
clock rate `f` positive on `U` (`hf`, mathematics), every reference value `f_P > 0` (`hfP`,
mathematics) and every field `v` with the bridge's speed `|v|² = C²(1 − (f_P/f)⁻²)` on `U` (`hv`,
the bridge's labels): `f ≤ f_P` at every place of `U`. So the family's grid holds no place where
`f > f_P`. Mathematics. Class: every space, every clock rate, every reference value, every field of
velocities, every set of places. -/
theorem joined_rods_needs_f_le {C : ℝ} (hC : C ≠ 0) (U : Set E) (f : E → ℝ) (fP : ℝ)
    (hf : ∀ y ∈ U, 0 < f y) (hfP : 0 < fP) (v : E → E)
    (hv : ∀ y ∈ U, ‖v y‖ ^ 2 = C ^ 2 * (1 - (fP / f y)⁻¹ ^ 2)) :
    ∀ y ∈ U, f y ≤ fP := by
  intro y hy
  have hfy := hf y hy
  have hC2 : 0 < C ^ 2 := by positivity
  have h0 : 0 ≤ C ^ 2 * (1 - (fP / f y)⁻¹ ^ 2) := by rw [← hv y hy]; positivity
  have h1 : (fP / f y)⁻¹ ^ 2 ≤ 1 := by
    have := (mul_nonneg_iff_of_pos_left hC2).mp h0
    linarith
  have h2 : (fP / f y)⁻¹ = f y / fP := inv_div fP (f y)
  rw [h2] at h1
  have h3 : f y / fP ≤ 1 := by
    have hpos : 0 ≤ f y / fP := by positivity
    nlinarith
  rwa [div_le_one hfP] at h3

/-- The clock share of the family whose shared time has the gradient `u`:
`F(u) = 2/(1 + √(1 + 4C²|u|²))`, the root in `(0, 1]` of `C²|u|²F² + F = 1` (positive:
`shareOf_pos`; a root: `shareOf_eq`; at most 1 and the only positive root: `shareOf_le_one`,
`shareOf_unique`). The 2 and the 4 are produced by the mathematics: the quadratic formula for
`aF² + F − 1 = 0`, `a = C²|u|²`, rationalized. A definition (REV-10,
R10-14 (b); added by LEAN-6E). -/
noncomputable def shareOf (C : ℝ) (u : E) : ℝ := 2 / (1 + Real.sqrt (1 + 4 * C ^ 2 * ‖u‖ ^ 2))

omit [InnerProductSpace ℝ E] in
/-- A step of `joined_rods_member`: the share is positive. Mathematics. -/
theorem shareOf_pos (C : ℝ) (u : E) : 0 < shareOf C u := by
  unfold shareOf
  positivity

omit [InnerProductSpace ℝ E] in
/-- A step of `joined_rods_member`: the share is a root of `C²|u|²F² + F = 1`. Mathematics. -/
theorem shareOf_eq (C : ℝ) (u : E) :
    C ^ 2 * ‖u‖ ^ 2 * shareOf C u ^ 2 + shareOf C u = 1 := by
  unfold shareOf
  set s := Real.sqrt (1 + 4 * C ^ 2 * ‖u‖ ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + 4 * C ^ 2 * ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (1 + s) ≠ 0 := by positivity
  field_simp
  nlinarith [hs2]

/-- **The class of `joined_rods_from_bridge` has a member for every function `ω` with a derivative,
every reference value `f_P > 0` and every `C ≠ 0`** (REV-10, R10-14 (b); added by LEAN-6E,
3 December 2026; CHECK-DERIV section 5). With `u = ∇ω` on `U` (`hω`, mathematics),
`F = F(u) = 2/(1 + √(1 + 4C²|u|²))`, `v = C²F·u` and `f = f_P·√F`: `f > 0` on `U`; the speed is
the bridge's, `|v|² = C²(1 − (f_P/f)⁻²)`; `F` is the share `1 − |v|²/C²` of `v`; and `ω` is the
time shared with the platforms, `∇ω = v/(C²F)` (the hypothesis `hw` of `joined_rods_from_bridge`).
The family moves along `∇ω`; its clock rate is a function of `|∇ω|` (by the definition of
`shareOf`), so, where `|∇ω|` has a derivative, its force is along `∇|∇ω|`, which need not be the
direction of `∇ω`: a family that does not move along the force. These two clauses are read from
the definitions and are not conjuncts of the statement. Every member of the class of
`joined_rods_from_bridge` is of this form, with `ω` its shared time (`joined_rods_class_is_member`).
That its members are straightest paths of the 4-metric is not stated here. Class: every space of
places, every function `ω` with a derivative on `U`, every reference value, every `C ≠ 0`; no
body, centre, number of bodies or region is named. -/
theorem joined_rods_member {C : ℝ} (hC : C ≠ 0) (U : Set E) (ω : E → ℝ) (u : E → E)
    (hω : ∀ y ∈ U, HasFDerivAt ω (innerSL ℝ (u y)) y) (fP : ℝ) (hfP : 0 < fP) :
    (∀ y ∈ U, 0 < fP * Real.sqrt (shareOf C (u y))) ∧
      (∀ y ∈ U, ‖(C ^ 2 * shareOf C (u y)) • u y‖ ^ 2 =
        C ^ 2 * (1 - (fP / (fP * Real.sqrt (shareOf C (u y))))⁻¹ ^ 2)) ∧
      (∀ y ∈ U, fallerF C ((C ^ 2 * shareOf C (u y)) • u y) = shareOf C (u y)) ∧
      ∀ y ∈ U, HasFDerivAt ω ((C ^ 2 * fallerF C ((C ^ 2 * shareOf C (u y)) • u y))⁻¹ •
        innerSL ℝ ((C ^ 2 * shareOf C (u y)) • u y)) y := by
  have hC2 : 0 < C ^ 2 := by positivity
  have hFfaller : ∀ y, fallerF C ((C ^ 2 * shareOf C (u y)) • u y) = shareOf C (u y) := by
    intro y
    have hq := shareOf_eq C (u y)
    unfold fallerF
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    linear_combination (-1 : ℝ) * hq
  refine ⟨fun y _ => by have := shareOf_pos C (u y); positivity, fun y _ => ?_,
    fun y _ => hFfaller y, fun y hy => ?_⟩
  · have hF := shareOf_pos C (u y)
    have hq := shareOf_eq C (u y)
    have hsq : Real.sqrt (shareOf C (u y)) ^ 2 = shareOf C (u y) := Real.sq_sqrt hF.le
    have hsq0 : 0 < Real.sqrt (shareOf C (u y)) := Real.sqrt_pos.mpr hF
    have e : (fP / (fP * Real.sqrt (shareOf C (u y))))⁻¹ = Real.sqrt (shareOf C (u y)) := by
      field_simp
    rw [e, hsq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination (C ^ 2) * hq
  · rw [hFfaller y]
    have hF := shareOf_pos C (u y)
    have hk : C ^ 2 * shareOf C (u y) ≠ 0 := by positivity
    convert hω y hy using 1
    ext z
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
      smul_eq_mul]
    field_simp

/-- Every vector `n` (every unit direction among them) in a finite-dimensional space of two or more
distance coordinates has a nonzero direction across it (mathematics: the orthogonal complement of
the line through `n` is not zero). The 2 is produced by the mathematics: it is the least number of
distance coordinates for which this holds for every `n ≠ 0`. -/
theorem exists_across [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E) (n : E) :
    ∃ w : E, w ≠ 0 ∧ inner ℝ n w = 0 := by
  have h1 : Module.finrank ℝ (ℝ ∙ n) ≤ 1 := by
    have h := finrank_span_le_card (R := ℝ) ({n} : Set E)
    simpa using h
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
  have h3 : (ℝ ∙ n)ᗮ ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h2
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨w, hw0, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw⟩

/-- **RC-2. The joined rods are free of the scale, and the bridge removes the β-family**
(RULERS_FROM_CYCLES, steps 4 and 5; its section 6).

For every real inner-product space `E`, every clock rate `f` and every reference value `f_P` (the
positive ones are the clock rates; the statement asks nothing of their sign), every direction `n`
and the joined rods `h(Γ) = 1 + (Γ² − 1) n n` with `Γ = f_P/f`:

* for every `N > 0`, the joined rods of `(N f, N f_P)` are those of `(f, f_P)`: one factor on every
  clock and on the reference value leaves the rods as they were;
* for every `β` and every direction `w ≠ 0` across `n` (`⟪n, w⟫ = 0`; it exists in every space of
  two or more distance coordinates, `exists_across`): the map `β²Γ² n n + β (1 − n n)` of the joined
  rods equals the joined rods `h(Γ′)` along the same direction `n`, for some factor `Γ′`, exactly
  when `β = 1` (and then `Γ′ = Γ` serves). Along another direction the answer depends on the
  number of distance coordinates: in three or more, only `β = 1` gives joined rods along any
  direction (`beta_removed_every_direction`); in two, for `Γ > 0`, `β = Γ⁻¹` gives the joined rods
  along the direction across `n` with the factor `√(Γ⁻¹)` (`beta_joined_two_coordinates`).

The β map here is split along `n`, the direction of the family's motion. It is the β-family of
the closed surfaces, which is split along the force, for the family that moves along the force.

Where no direction across `n` exists (a space of one distance coordinate) the second part is not
what holds: there every `β` gives the joined form with `Γ′ = βΓ` (`beta_joined_without_across`).
Mathematics (algebra). Class:
every space, every clock rate, every reference value, every `N`, every `β`, every direction. -/
theorem joined_rods_scale_free (f fP : ℝ) (n : E) :
    (∀ N : ℝ, 0 < N → ∀ ξ : E, joinedRods (N * fP / (N * f)) n ξ = joinedRods (fP / f) n ξ) ∧
      ∀ β : ℝ, ∀ w : E, w ≠ 0 → inner ℝ n w = 0 →
        ((∃ Γ' : ℝ, ∀ ξ : E, betaRods β (fP / f) n ξ = joinedRods Γ' n ξ) ↔ β = 1) := by
  refine ⟨fun N hN ξ => ?_, fun β w hw hnw =>
    ⟨fun ⟨Γ', hΓ'⟩ => ?_, fun hβ => ⟨fP / f, fun ξ => ?_⟩⟩⟩
  · rw [mul_div_mul_left _ _ hN.ne']
  · have e := hΓ' w
    unfold betaRods joinedRods at e
    simp only [hnw, mul_zero, zero_smul, sub_zero, zero_add, add_zero] at e
    have e2 : (β - 1) • w = 0 := by rw [sub_smul, e, one_smul, sub_self]
    have := (smul_eq_zero.mp e2).resolve_right hw
    linarith
  · rw [hβ]
    unfold betaRods joinedRods
    rw [one_pow, one_mul, one_smul, sub_eq_add_neg, ← neg_smul]
    rw [add_comm (((fP / f) ^ 2 * inner ℝ n ξ) • n), add_assoc, ← add_smul]
    congr 2
    ring

end JoinedRods

end Proofs.General.Scale

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.Scale.faller_split_place
#print axioms Proofs.General.Scale.faller_rulers_det
#print axioms Proofs.General.Scale.faller_split
#print axioms Proofs.General.Scale.product_constant
#print axioms Proofs.General.Scale.free_amount_constant
#print axioms Proofs.General.Scale.bridge_between_two_places
#print axioms Proofs.General.Scale.bridge_between_two_places_at_rest
#print axioms Proofs.General.Scale.joined_rods_from_bridge
#print axioms Proofs.General.Scale.joinedRods_inverse
#print axioms Proofs.General.Scale.joined_rods_inverse
#print axioms Proofs.General.Scale.joined_rods_inverse_reference_A
#print axioms Proofs.General.Scale.joined_rods_needs_f_le
#print axioms Proofs.General.Scale.shareOf_pos
#print axioms Proofs.General.Scale.shareOf_eq
#print axioms Proofs.General.Scale.joined_rods_member
#print axioms Proofs.General.Scale.exists_across
#print axioms Proofs.General.Scale.joined_rods_scale_free

/-! ## Added 4 December 2026: the temporary observer (Document 6, 3.3 (x))

Added at the end of the file, so that no line above moves. The claim: `temporary_observer_form`.
The physics proof is Document 6's section 7.1, step 8. Which of Einstein's objects it tests: none.
-/

namespace Proofs.General.Scale

section TemporaryObserver

open Matrix

/-- **The shear `(dT, dx) ↦ (dT, dx − V dT)`** on the labels of one time coordinate and any number
of distance coordinates: the change from labels that move with the velocity `V` to labels that do
not. A definition. -/
def shearTV {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι → ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks 1 0 (-Matrix.of fun i (_ : Unit) => V i) 1

/-- **The matrix of the form `−C²dT² + σ(dx − V dT, dx − V dT)`**: the form `−C²dT² + σ(dy, dy)`
read through the shear `y = x − V T` (`shearTV`). A definition; its quadratic form is the stated
form, conjunct (iii) of `temporary_observer_form`. -/
def tempObserverForm {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ℝ) (σ : Matrix ι ι ℝ)
    (V : ι → ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  (shearTV V)ᵀ * fromBlocks (-(C ^ 2) • (1 : Matrix Unit Unit ℝ)) 0 0 σ * shearTV V

/-- **The temporary observer: the form `−C²dT² + σ(dx − V dT, dx − V dT)` is not degenerate at any
velocity, the place where the clock rate in A's units is zero included; wherever `F ≠ 0` it splits
into a time part and `h`, which are a clock rate `√F` and rulers exactly where `F > 0`
(`temporary_observer_rulers`).**

For every finite set `ι` of distance coordinates (three distance coordinates, the specific case the
author allows, are one instance; any number by the same algebra), every symmetric positive definite
`σ` (rulers), every velocity `V`, and every `C ≠ 0`, with `F = 1 − σ(V, V)/C²` (the coefficient of
`dT²` is `−C²F`: `F` is the square of the clock rate in A's units of the labels that move with `V`):

* (i) the matrix of the form has determinant `−C²·det σ`;
* (ii) it is not zero, for every `V`: the form is not degenerate where `F = 0`, where the clock rate
  in A's units is zero;
* (iii) its quadratic form at every `(dT, dx)` is `−C²dT² + σ(dx − V dT, dx − V dT)`;
* (iv) where `F ≠ 0` it equals `−C²F·(dT + σ(V, dx)/(C²F))² + h(dx, dx)` with
  `h = σ + (σV)⊗(σV)/(C²F)`; where `F > 0` this is a clock rate `√F` and rulers `h`, with the time
  `dT + σ(V, dx)/(C²F)`; where `F < 0` the identity holds, but the coefficient of the time is
  positive and `h(V, V) = C²(1 − F)/F < 0`, so it is not a clock rate and rulers there
  (`temporary_observer_rulers`).

Hypotheses, with their labels: `hC`, `hσ` (mathematics: the rulers are symmetric positive definite);
the form itself, `−C²dT² + σ(dx − V dT, dx − V dT)`, is the line element of labels that move with the
velocity `V` relative to the platforms: DEFINITION (Document 6, 3.3 (x)). Class (G3): every number of
distance coordinates, every rulers, every velocity, every `C ≠ 0`. GENERAL. No body, centre, number
of bodies, chosen clock, power or special place. Which of Einstein's objects it tests: none. The
premise of general relativity it touches (Document 6, 3.3: E3): that only a metric obtained from
field equations relates observers at different places. This statement is algebra on the description
of a family in free motion; it uses no field equation, and that description is not degenerate at any
velocity, the place where the clock rate in A's units is zero included.

Gate: G1 Document 6, 3.3 (x); G2 no theorem of the library has this form or its determinant; G3
GENERAL; G4 pass; G5 pass; G6 it weakens nothing on file; G7 needed: without it 3.3 (x) of Document 6
has no Lean statement; G8 N (one new general proof); G9 its physics proof is Document 6's section
7.1, step 8, no new physics proof. -/
theorem temporary_observer_form {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ℝ) (hC : C ≠ 0)
    (σ : Matrix ι ι ℝ) (hσ : σ.PosDef) (V : ι → ℝ) :
    (tempObserverForm C σ V).det = -C ^ 2 * σ.det ∧
    (tempObserverForm C σ V).det ≠ 0 ∧
    (∀ (dT : ℝ) (dx : ι → ℝ),
      Sum.elim (fun _ => dT) dx ⬝ᵥ (tempObserverForm C σ V *ᵥ Sum.elim (fun _ => dT) dx) =
        -C ^ 2 * dT ^ 2 + (dx - dT • V) ⬝ᵥ (σ *ᵥ (dx - dT • V))) ∧
    (∀ (dT : ℝ) (dx : ι → ℝ), 1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2 ≠ 0 →
      -C ^ 2 * dT ^ 2 + (dx - dT • V) ⬝ᵥ (σ *ᵥ (dx - dT • V)) =
        -C ^ 2 * (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2) *
            (dT + (σ *ᵥ V) ⬝ᵥ dx / (C ^ 2 * (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2))) ^ 2 +
          dx ⬝ᵥ ((σ + (C ^ 2 * (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2))⁻¹ •
            Matrix.vecMulVec (σ *ᵥ V) (σ *ᵥ V)) *ᵥ dx)) := by
  have hP : (shearTV V).det = 1 := by
    unfold shearTV
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
  have hD : (fromBlocks (-(C ^ 2) • (1 : Matrix Unit Unit ℝ)) 0 0 σ).det = -C ^ 2 * σ.det := by
    rw [det_fromBlocks_zero₁₂, det_smul, det_one]
    simp
  have hdet : (tempObserverForm C σ V).det = -C ^ 2 * σ.det := by
    unfold tempObserverForm
    rw [det_mul, det_mul, det_transpose, hP, hD]
    ring
  have hsym : σᵀ = σ := hσ.1
  have hquad : ∀ (dT : ℝ) (dx : ι → ℝ),
      Sum.elim (fun _ => dT) dx ⬝ᵥ (tempObserverForm C σ V *ᵥ Sum.elim (fun _ => dT) dx) =
        -C ^ 2 * dT ^ 2 + (dx - dT • V) ⬝ᵥ (σ *ᵥ (dx - dT • V)) := by
    intro dT dx
    set w : Unit ⊕ ι → ℝ := Sum.elim (fun _ => dT) dx
    have hPw : shearTV V *ᵥ w = Sum.elim (fun _ => dT) (dx - dT • V) := by
      unfold shearTV
      rw [fromBlocks_mulVec]
      congr 1
      · funext u
        simp [w]
      · funext i
        simp [w, mulVec, dotProduct, sub_eq_neg_add, mul_comm]
    unfold tempObserverForm
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hPw,
      fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim]
    simp [mulVec, dotProduct]
    ring
  refine ⟨hdet, ?_, hquad, ?_⟩
  · rw [hdet]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hC)) hσ.det_pos.ne'
  · intro dT dx hF
    set a := V ⬝ᵥ (σ *ᵥ V)
    set F := 1 - a / C ^ 2 with hFdef
    have hb : dx ⬝ᵥ (σ *ᵥ V) = (σ *ᵥ V) ⬝ᵥ dx := dotProduct_comm _ _
    have hVσ : V ᵥ* σ = σ *ᵥ V := by rw [← vecMul_transpose, hsym]
    have hVdx : V ⬝ᵥ (σ *ᵥ dx) = (σ *ᵥ V) ⬝ᵥ dx := by
      rw [dotProduct_mulVec, hVσ]
    have hdxV : dx ⬝ᵥ (σ *ᵥ V) = (σ *ᵥ V) ⬝ᵥ dx := hb
    have hexp : (dx - dT • V) ⬝ᵥ (σ *ᵥ (dx - dT • V)) =
        dx ⬝ᵥ (σ *ᵥ dx) - 2 * dT * ((σ *ᵥ V) ⬝ᵥ dx) + dT ^ 2 * a := by
      rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, hdxV, hVdx]
      simp only [smul_eq_mul, a, dotProduct_smul]
      ring
    have hvv : ∀ u : ι → ℝ, vecMulVec u u *ᵥ dx = (u ⬝ᵥ dx) • u := by
      intro u
      ext i
      simp only [mulVec, dotProduct, vecMulVec, of_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hh : dx ⬝ᵥ ((σ + (C ^ 2 * F)⁻¹ • vecMulVec (σ *ᵥ V) (σ *ᵥ V)) *ᵥ dx) =
        dx ⬝ᵥ (σ *ᵥ dx) + ((σ *ᵥ V) ⬝ᵥ dx) ^ 2 / (C ^ 2 * F) := by
      rw [add_mulVec, dotProduct_add, smul_mulVec, hvv, dotProduct_smul, dotProduct_smul, hdxV]
      simp only [smul_eq_mul]
      ring
    rw [hexp, hh]
    have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC
    have ha : a = C ^ 2 * (1 - F) := by rw [hFdef]; field_simp; ring
    field_simp
    linear_combination (C ^ 2 * dT ^ 2 * F) * ha

/-- **The split of the temporary observer is a clock rate and rulers exactly where `F > 0`.** For
every finite set of distance coordinates, every symmetric positive definite `σ`, every `V`, every
`C ≠ 0`, with `F = 1 − σ(V, V)/C²` and `h = σ + (σV)⊗(σV)/(C²F)` (conjunct (iv) of
`temporary_observer_form`): where `F > 0`, `h` is symmetric positive definite (rulers, and `√F` a
clock rate); where `F ≠ 0`, `h(V, V) = C²(1 − F)/F`; where `F < 0`, `h(V, V) < 0`, so `h` is not
rulers there (and the coefficient `−C²F` of the time is positive). Mathematics. Which of Einstein's
objects it tests: none. The premise of general relativity it bears on is that of
`temporary_observer_form` (Document 6, 3.3: E3).

Gate: G1 Document 6, 3.3 (x) ("splits as a clock rate and rulers"); G2 not on file; G3 GENERAL
(every number of distance coordinates, every rulers, every velocity); G4 pass; G6 it makes (iv) of
`temporary_observer_form` exact; G7 needed for the reading of (iv); G8 one step. -/
theorem temporary_observer_rulers {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ℝ) (hC : C ≠ 0)
    (σ : Matrix ι ι ℝ) (hσ : σ.PosDef) (V : ι → ℝ) :
    (0 < 1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2 →
      (σ + (C ^ 2 * (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2))⁻¹ • vecMulVec (σ *ᵥ V) (σ *ᵥ V)).PosDef) ∧
    (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2 ≠ 0 →
      V ⬝ᵥ ((σ + (C ^ 2 * (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2))⁻¹ • vecMulVec (σ *ᵥ V) (σ *ᵥ V)) *ᵥ V) =
        C ^ 2 * (V ⬝ᵥ (σ *ᵥ V) / C ^ 2) / (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2)) ∧
    (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2 < 0 →
      V ⬝ᵥ ((σ + (C ^ 2 * (1 - V ⬝ᵥ (σ *ᵥ V) / C ^ 2))⁻¹ • vecMulVec (σ *ᵥ V) (σ *ᵥ V)) *ᵥ V) < 0)
    := by
  set a := V ⬝ᵥ (σ *ᵥ V) with ha
  set F := 1 - a / C ^ 2 with hF
  have hC2 : 0 < C ^ 2 := by positivity
  have hvv : ∀ u w : ι → ℝ, vecMulVec u u *ᵥ w = (u ⬝ᵥ w) • u := by
    intro u w
    ext i
    simp only [mulVec, dotProduct, vecMulVec, of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsym : σᵀ = σ := hσ.1
  have hquad : ∀ w : ι → ℝ, w ⬝ᵥ ((σ + (C ^ 2 * F)⁻¹ • vecMulVec (σ *ᵥ V) (σ *ᵥ V)) *ᵥ w) =
      w ⬝ᵥ (σ *ᵥ w) + ((σ *ᵥ V) ⬝ᵥ w) ^ 2 / (C ^ 2 * F) := by
    intro w
    rw [add_mulVec, dotProduct_add, smul_mulVec, hvv, dotProduct_smul, dotProduct_smul,
      dotProduct_comm w (σ *ᵥ V)]
    simp only [smul_eq_mul]
    ring
  have hVV : (σ *ᵥ V) ⬝ᵥ V = a := by rw [ha, dotProduct_comm]
  have hval : F ≠ 0 → V ⬝ᵥ ((σ + (C ^ 2 * F)⁻¹ • vecMulVec (σ *ᵥ V) (σ *ᵥ V)) *ᵥ V) =
      C ^ 2 * (a / C ^ 2) / F := by
    intro hF0
    rw [hquad, hVV, ← ha]
    have ha' : a = C ^ 2 * (1 - F) := by rw [hF]; field_simp; ring
    rw [ha']
    field_simp
    ring
  refine ⟨fun hFpos => ?_, hval, fun hFneg => ?_⟩
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
    · refine IsHermitian.add hσ.1 ?_
      refine IsHermitian.ext fun i j => ?_
      simp [vecMulVec, mul_comm]
    · simp only [star_trivial]
      rw [hquad]
      have h1 : 0 < w ⬝ᵥ (σ *ᵥ w) := by simpa using hσ.dotProduct_mulVec_pos hw
      have h2 : 0 ≤ ((σ *ᵥ V) ⬝ᵥ w) ^ 2 / (C ^ 2 * F) := by positivity
      linarith
  · rw [hval hFneg.ne]
    have ha' : a / C ^ 2 = 1 - F := by rw [hF]; ring
    rw [ha']
    have : 0 < C ^ 2 * (1 - F) := by nlinarith
    rw [mul_div_assoc]
    have : C ^ 2 * ((1 - F) / F) = C ^ 2 * (1 - F) / F := by ring
    rw [this]
    exact div_neg_of_pos_of_neg (by nlinarith) hFneg

end TemporaryObserver

end Proofs.General.Scale

#print axioms Proofs.General.Scale.temporary_observer_form
#print axioms Proofs.General.Scale.temporary_observer_rulers

/-! ## Added 4 December 2026 (REV-12, R12-61, R12-62, R12-64, R12-66): the β map along every
direction; the share; the class of the joined rods; the grid over all of space

Added at the end of the file, so that no line above moves. Each statement is mathematics. Their
physics proofs are `RULERS_FROM_CYCLES.md`, steps 4 and 5 (the β map), and Document 6's section 7.1
(the families that do not move along the force, and the reference of a grid over all of space).
Which of Einstein's objects they test: none.
-/

namespace Proofs.General.Scale

section JoinedRodsAdded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The β map along `n` is of the joined form along another direction `n'` only for `β = 1`,
wherever a nonzero direction lies across both** (REV-12, R12-61, E1). For every `β`, `Γ`, `Γ′` and
every two directions `n`, `n'` with a nonzero `w` across both (`⟪n, w⟫ = 0`, `⟪n', w⟫ = 0`): if
the map `β²Γ² n n + β (1 − n n)` of the joined rods along `n` equals the joined rods `h(Γ′)` along
`n'`, then `β = 1`. Mathematics. Class: every space, every `β`, `Γ`, `Γ′`, every two directions;
no body, centre, number of bodies or region is named. -/
theorem beta_joined_any_direction (β Γ Γ' : ℝ) (n n' : E)
    (hw : ∃ w : E, w ≠ 0 ∧ inner ℝ n w = 0 ∧ inner ℝ n' w = 0)
    (h : ∀ ξ : E, betaRods β Γ n ξ = joinedRods Γ' n' ξ) : β = 1 := by
  obtain ⟨w, hw0, hnw, hn'w⟩ := hw
  have e := h w
  unfold betaRods joinedRods at e
  simp only [hnw, hn'w, mul_zero, zero_smul, sub_zero, zero_add, add_zero] at e
  have e2 : (β - 1) • w = 0 := by rw [sub_smul, e, one_smul, sub_self]
  have := (smul_eq_zero.mp e2).resolve_right hw0
  linarith

/-- **In every space of three or more distance coordinates, every two directions have a nonzero
direction across both** (REV-12, R12-61, E2). The 3 is produced by the mathematics: the span of two
vectors has at most two dimensions, so its orthogonal complement is not zero in three or more;
`beta_joined_two_coordinates` shows that the conclusion of `beta_removed_every_direction` fails in
two. Mathematics. Class: every finite-dimensional space of three or more distance coordinates, every
two vectors; no body, centre, number of bodies or region is named. -/
theorem exists_across_two [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) (n n' : E) :
    ∃ w : E, w ≠ 0 ∧ inner ℝ n w = 0 ∧ inner ℝ n' w = 0 := by
  classical
  let K : Submodule ℝ E := Submodule.span ℝ ({n, n'} : Set E)
  have h1 : Module.finrank ℝ K ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({n, n'} : Finset E)
    have h2 : ({n, n'} : Finset E).card ≤ 2 := Finset.card_le_two
    have e : ((({n, n'} : Finset E) : Set E)) = ({n, n'} : Set E) := by simp
    unfold Set.finrank at h
    rw [e] at h
    exact h.trans h2
  have h2 := Submodule.finrank_add_finrank_orthogonal K
  have h3 : Kᗮ ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h2
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  refine ⟨w, hw0, ?_, ?_⟩
  · exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (by simp)) hw
  · exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (by simp)) hw

/-- **In every space of three or more distance coordinates, the bridge removes the β-family along
every direction** (REV-12, R12-61, E3). For every `β`, `Γ` and every direction `n`: the map
`β²Γ² n n + β (1 − n n)` of the joined rods along `n` equals the joined rods along some direction
`n'` with some factor `Γ′` exactly when `β = 1`. With it, Document 6, 3.3 (ix)'s "is of the joined
form exactly when β = 1" holds along every direction in the documents' three distance coordinates.
Mathematics. Class: every space of three or more distance coordinates (E2, E3), every `β`, `Γ`,
`Γ′`, every two directions; no body, centre, number of bodies or region is named. -/
theorem beta_removed_every_direction [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E)
    (β Γ : ℝ) (n : E) :
    (∃ Γ' : ℝ, ∃ n' : E, ∀ ξ : E, betaRods β Γ n ξ = joinedRods Γ' n' ξ) ↔ β = 1 := by
  constructor
  · rintro ⟨Γ', n', h⟩
    exact beta_joined_any_direction β Γ Γ' n n' (exists_across_two hE n n') h
  · intro hβ
    refine ⟨Γ, n, fun ξ => ?_⟩
    rw [hβ]
    unfold betaRods joinedRods
    rw [one_pow, one_mul, one_smul, sub_eq_add_neg, ← neg_smul]
    rw [add_comm ((Γ ^ 2 * inner ℝ n ξ) • n), add_assoc, ← add_smul]
    congr 2
    ring

/-- **In a space of two distance coordinates the direction of the joined form matters** (REV-12,
R12-62, E4). For every `Γ > 0` and every pair `n`, `n'` with `ξ = ⟪n, ξ⟫ n + ⟪n', ξ⟫ n'` for every
`ξ` (every orthonormal basis of the space is one: `two_coordinates_meet`), the β map with
`β = Γ⁻¹` is the joined rods along `n'` with the factor `√(Γ⁻¹)`. So for `Γ ≠ 1` a `β ≠ 1` gives
the joined form along the direction across `n`; "of the joined form exactly when `β = 1`" holds
along `n`. Mathematics. Class: every `Γ > 0` and every pair `n`, `n'` with
`ξ = ⟪n, ξ⟫ n + ⟪n', ξ⟫ n'` for every `ξ` (every orthonormal basis of a space of two distance
coordinates is one: `two_coordinates_meet`); no body, centre, number of bodies or region is named. -/
theorem beta_joined_two_coordinates (Γ : ℝ) (hΓ : 0 < Γ) (n n' : E)
    (hspan : ∀ ξ : E, ξ = inner ℝ n ξ • n + inner ℝ n' ξ • n') :
    ∀ ξ : E, betaRods Γ⁻¹ Γ n ξ = joinedRods (Real.sqrt Γ⁻¹) n' ξ := by
  intro ξ
  have hs : Real.sqrt Γ⁻¹ ^ 2 = Γ⁻¹ := Real.sq_sqrt (by positivity)
  have h := hspan ξ
  have hperp : ξ - inner ℝ n ξ • n = inner ℝ n' ξ • n' := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact h
  unfold betaRods joinedRods
  rw [hperp, hs]
  have hΓ2 : Γ⁻¹ ^ 2 * Γ ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hΓ.ne', one_pow]
  rw [hΓ2, one_mul, smul_smul]
  rw [show ξ + ((Γ⁻¹ - 1) * inner ℝ n' ξ) • n' =
      (inner ℝ n ξ • n + inner ℝ n' ξ • n') + ((Γ⁻¹ - 1) * inner ℝ n' ξ) • n' from by rw [← h]]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

/-- **Every orthonormal basis of a space of two distance coordinates meets the hypothesis of
`beta_joined_two_coordinates`** (REV-12, R12-62, E6; the indices 0 and 1 are labels). Mathematics:
the member of that statement's class. -/
theorem two_coordinates_meet (b : OrthonormalBasis (Fin 2) ℝ E) :
    ∀ ξ : E, ξ = inner ℝ (b 0) ξ • b 0 + inner ℝ (b 1) ξ • b 1 := by
  intro ξ
  have h := b.sum_repr' ξ
  rw [Fin.sum_univ_two] at h
  exact h.symm

/-- **Where no nonzero direction lies across the unit `n` (a space of one distance coordinate),
every `β` gives the joined form along `n` with the factor `βΓ`** (REV-12, R12-62, E5): the
sentence of the docstring of `joined_rods_scale_free` as a statement. Mathematics. Class: every
`β`, `Γ`, every unit `n` with no nonzero direction across it; no body, centre, number of bodies or
region is named. -/
theorem beta_joined_without_across (β Γ : ℝ) (n : E) (hn : ‖n‖ = 1)
    (hno : ∀ w : E, inner ℝ n w = 0 → w = 0) :
    ∀ ξ : E, betaRods β Γ n ξ = joinedRods (β * Γ) n ξ := by
  intro ξ
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hperp : ξ - inner ℝ n ξ • n = 0 := by
    apply hno
    rw [inner_sub_right, real_inner_smul_right, hnn, mul_one, sub_self]
  have hξ : ξ = inner ℝ n ξ • n := by
    have := hperp
    rw [sub_eq_zero] at this
    exact this
  unfold betaRods joinedRods
  rw [hperp, smul_zero, add_zero]
  conv_rhs => rw [hξ]
  rw [← add_smul]
  have e : inner ℝ n (inner ℝ n ξ • n) = inner ℝ n ξ := by
    rw [real_inner_smul_right, hnn, mul_one]
  rw [e]
  congr 1
  ring

omit [InnerProductSpace ℝ E] in
/-- **The share is at most 1** (REV-12, R12-64, B1). For every `C` and every `u`:
`shareOf C u ≤ 1`. Mathematics. Class: every space, every `C`, every `u`. -/
theorem shareOf_le_one (C : ℝ) (u : E) : shareOf C u ≤ 1 := by
  unfold shareOf
  have h0 : (1 : ℝ) ≤ 1 + 4 * C ^ 2 * ‖u‖ ^ 2 := by
    have : 0 ≤ 4 * C ^ 2 * ‖u‖ ^ 2 := by positivity
    linarith
  have h1 : 1 ≤ Real.sqrt (1 + 4 * C ^ 2 * ‖u‖ ^ 2) := by
    have := Real.sqrt_le_sqrt h0
    rwa [Real.sqrt_one] at this
  rw [div_le_one (by positivity)]
  linarith

omit [InnerProductSpace ℝ E] in
/-- **The share is the only positive root of `C²|u|²F² + F = 1`** (REV-12, R12-64, B2). For every
`C`, every `u` and every `F > 0` with `C²|u|²F² + F = 1`: `F = shareOf C u`. Mathematics. Class:
every space, every `C`, every `u`, every `F > 0`. -/
theorem shareOf_unique (C : ℝ) (u : E) (F : ℝ) (hF : 0 < F)
    (h : C ^ 2 * ‖u‖ ^ 2 * F ^ 2 + F = 1) : F = shareOf C u := by
  have hS := shareOf_pos C u
  have hq := shareOf_eq C u
  have ha : 0 ≤ C ^ 2 * ‖u‖ ^ 2 := by positivity
  have hfac : (F - shareOf C u) * (C ^ 2 * ‖u‖ ^ 2 * (F + shareOf C u) + 1) = 0 := by
    linear_combination h - hq
  have hpos : 0 < C ^ 2 * ‖u‖ ^ 2 * (F + shareOf C u) + 1 := by positivity
  have := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  linarith

/-- **The class of `joined_rods_from_bridge` is exactly the family of `joined_rods_member` for its
own shared time** (REV-12, R12-64, C1). For every `C ≠ 0`, every set `U` of places, every clock rate
`f > 0` on `U`, every reference value `f_P > 0`, every field of velocities `v` with the bridge's
speed `|v|² = C²(1 − (f_P/f)⁻²)` on `U` (`hv`: the bridge, with its labels) and every time `w`
shared with the platforms, `∇w = v/(C²F)` on `U` (`hw`: the class), at every place of `U`, with
`u = v/(C²F)`: `∇w = u`; the share of `v` is `shareOf C u`; `v = C²·shareOf C u · u`; the clock
rate is `f = f_P·√(shareOf C u)`; and the shared time meets `C²|∇w|²(f/f_P)⁴ = 1 − (f/f_P)²` (its
gradient's size is fixed by the clock rate). So in every family with the bridge's speed and a time
shared with the platforms, the clock rate is a function of `|∇w|` alone, and the family moves along
`∇w`. Labels: `hv` the bridge's speed (the bridge's labels); `hw` the class; the rest mathematics;
the conclusions mathematics. Class: every space of places, every clock rate, every reference
value, every family with the bridge's speed and a shared time, every set of places; no body,
centre, number of bodies or region is named. -/
theorem joined_rods_class_is_member {C : ℝ} (hC : C ≠ 0) (U : Set E) (f : E → ℝ) (fP : ℝ)
    (hf : ∀ y ∈ U, 0 < f y) (hfP : 0 < fP) (v : E → E)
    (hv : ∀ y ∈ U, ‖v y‖ ^ 2 = C ^ 2 * (1 - (fP / f y)⁻¹ ^ 2)) (w : E → ℝ)
    (hw : ∀ y ∈ U, HasFDerivAt w ((C ^ 2 * fallerF C (v y))⁻¹ • innerSL ℝ (v y)) y) :
    ∀ y ∈ U,
      HasFDerivAt w (innerSL ℝ ((C ^ 2 * fallerF C (v y))⁻¹ • v y)) y ∧
      fallerF C (v y) = shareOf C ((C ^ 2 * fallerF C (v y))⁻¹ • v y) ∧
      v y = (C ^ 2 * shareOf C ((C ^ 2 * fallerF C (v y))⁻¹ • v y)) •
        ((C ^ 2 * fallerF C (v y))⁻¹ • v y) ∧
      f y = fP * Real.sqrt (shareOf C ((C ^ 2 * fallerF C (v y))⁻¹ • v y)) ∧
      C ^ 2 * ‖(C ^ 2 * fallerF C (v y))⁻¹ • v y‖ ^ 2 * ((f y / fP) ^ 2) ^ 2 =
        1 - (f y / fP) ^ 2 := by
  intro y hy
  obtain ⟨hFpos, hF2, -⟩ := joined_rods_from_bridge hC U f fP hf hfP v hv w hw y hy
  set F := fallerF C (v y) with hFdef
  have hC2 : 0 < C ^ 2 := by positivity
  have hk : C ^ 2 * F ≠ 0 := by positivity
  set u := (C ^ 2 * F)⁻¹ • v y with hudef
  have hgrad : HasFDerivAt w (innerSL ℝ u) y := by
    convert hw y hy using 1
    ext z
    simp only [hudef, innerSL_apply_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      smul_eq_mul]
    rfl
  have hvF : ‖v y‖ ^ 2 = C ^ 2 * (1 - F) := by
    rw [hFdef]; unfold fallerF; field_simp; ring
  have hroot : C ^ 2 * ‖u‖ ^ 2 * F ^ 2 + F = 1 := by
    rw [hudef, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hvF]
    field_simp
    ring
  have hshare : F = shareOf C u := shareOf_unique C u F hFpos hroot
  have hvu : v y = (C ^ 2 * shareOf C u) • u := by
    rw [← hshare, hudef, smul_smul, mul_inv_cancel₀ hk, one_smul]
  have hfy := hf y hy
  have hq : 0 < f y / fP := div_pos hfy hfP
  have hFq : F = (f y / fP) ^ 2 := by rw [hF2, inv_div]
  have hsq : Real.sqrt F = f y / fP := by
    rw [hFq, Real.sqrt_sq hq.le]
  have hfeq : f y = fP * Real.sqrt (shareOf C u) := by
    rw [← hshare, hsq]
    field_simp
  have heik : C ^ 2 * ‖u‖ ^ 2 * ((f y / fP) ^ 2) ^ 2 = 1 - (f y / fP) ^ 2 := by
    rw [← hFq]; linarith
  exact ⟨hgrad, hshare, hvu, hfeq, heik⟩

omit [InnerProductSpace ℝ E] in
/-- **Under the speed of the bridge, the family is at rest exactly where the clock rate is the
reference value** (REV-12, R12-66, D1). For every `C ≠ 0`, every set `U`, every clock rate `f > 0`
on `U`, every reference value `f_P > 0` and every field of velocities `v` with the bridge's speed
on `U`: at every place of `U`, `v = 0` exactly when `f = f_P`. Labels: `hv` the bridge's speed (the
bridge's labels); the rest mathematics. Class: every space, every clock rate, every reference value,
every field of velocities; no body, centre, number of bodies or region is named. -/
theorem joined_rods_at_rest_iff {C : ℝ} (hC : C ≠ 0) (U : Set E) (f : E → ℝ) (fP : ℝ)
    (hf : ∀ y ∈ U, 0 < f y) (hfP : 0 < fP) (v : E → E)
    (hv : ∀ y ∈ U, ‖v y‖ ^ 2 = C ^ 2 * (1 - (fP / f y)⁻¹ ^ 2)) :
    ∀ y ∈ U, v y = 0 ↔ f y = fP := by
  intro y hy
  have hfy := hf y hy
  have hC2 : 0 < C ^ 2 := by positivity
  have e : (fP / f y)⁻¹ = f y / fP := inv_div fP (f y)
  have hv' := hv y hy
  rw [e] at hv'
  constructor
  · intro h0
    rw [h0, norm_zero] at hv'
    have h1 : (f y / fP) ^ 2 = 1 := by
      have : C ^ 2 * (1 - (f y / fP) ^ 2) = 0 := by rw [← hv']; ring
      have := (mul_eq_zero.mp this).resolve_left hC2.ne'
      linarith
    have hq : 0 < f y / fP := div_pos hfy hfP
    have h2 : f y / fP = 1 := by
      have hfac : (f y / fP - 1) * (f y / fP + 1) = 0 := by linear_combination h1
      have := (mul_eq_zero.mp hfac).resolve_right (by linarith)
      linarith
    rwa [div_eq_one_iff_eq hfP.ne'] at h2
  · intro h
    rw [h, div_self hfP.ne', one_pow, sub_self, mul_zero] at hv'
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hv')

/-- **A grid over all of space has the observer at infinite distance as its reference** (REV-12,
R12-66, D2). For every nontrivial space of places, every `C ≠ 0`, every clock rate `f > 0` at
every place that tends to 1 at infinite distance (`hfar`, along `cocompact E`: the DEFINITION of
A's units at infinite distance), every reference value `f_P > 0` and every field of velocities `v`
with the bridge's speed at every place (`hv`, the bridge's labels): `1 ≤ f_P`, and the members come
to rest at infinite distance (`|v|² → 0`) exactly when `f_P = 1`. It carries Document 6, 3.3
(viii)'s "so a grid over all of space has the observer at infinite distance as its reference".
Labels: as said; the rest mathematics. Class: every nontrivial space, every clock rate, every
reference value, every field of velocities; no body, centre, number of bodies or region is
named. -/
theorem joined_rods_over_all_space [Nontrivial E] {C : ℝ} (hC : C ≠ 0) (f : E → ℝ) (fP : ℝ)
    (hf : ∀ y, 0 < f y) (hfP : 0 < fP) (v : E → E)
    (hv : ∀ y, ‖v y‖ ^ 2 = C ^ 2 * (1 - (fP / f y)⁻¹ ^ 2))
    (hfar : Tendsto f (cocompact E) (𝓝 1)) :
    1 ≤ fP ∧ (Tendsto (fun y => ‖v y‖ ^ 2) (cocompact E) (𝓝 0) ↔ fP = 1) := by
  have hle := joined_rods_needs_f_le hC Set.univ f fP (fun y _ => hf y) hfP v
    (fun y _ => hv y)
  have h1 : 1 ≤ fP := le_of_tendsto' hfar (fun y => hle y (Set.mem_univ y))
  refine ⟨h1, ?_⟩
  have hform : (fun y => ‖v y‖ ^ 2) = fun y => C ^ 2 * (1 - (f y / fP) ^ 2) := by
    funext y
    rw [hv y, inv_div]
  have hcont : Continuous (fun t : ℝ => C ^ 2 * (1 - (t / fP) ^ 2)) := by continuity
  have hlim : Tendsto (fun y => ‖v y‖ ^ 2) (cocompact E) (𝓝 (C ^ 2 * (1 - (1 / fP) ^ 2))) := by
    rw [hform]
    exact (hcont.tendsto 1).comp hfar
  have hC2 : 0 < C ^ 2 := by positivity
  constructor
  · intro h0
    have hu := tendsto_nhds_unique hlim h0
    have := (mul_eq_zero.mp hu).resolve_left hC2.ne'
    have h2 : (1 / fP) ^ 2 = 1 := by linarith
    have hq : 0 < 1 / fP := by positivity
    have h3 : 1 / fP = 1 := by
      have hfac : (1 / fP - 1) * (1 / fP + 1) = 0 := by linear_combination h2
      have := (mul_eq_zero.mp hfac).resolve_right (by linarith)
      linarith
    rw [div_eq_one_iff_eq hfP.ne'] at h3
    exact h3.symm
  · intro h
    rw [h, div_one, one_pow, sub_self, mul_zero] at hlim
    exact hlim

end JoinedRodsAdded

end Proofs.General.Scale

#print axioms Proofs.General.Scale.beta_joined_any_direction
#print axioms Proofs.General.Scale.exists_across_two
#print axioms Proofs.General.Scale.beta_removed_every_direction
#print axioms Proofs.General.Scale.beta_joined_two_coordinates
#print axioms Proofs.General.Scale.two_coordinates_meet
#print axioms Proofs.General.Scale.beta_joined_without_across
#print axioms Proofs.General.Scale.shareOf_le_one
#print axioms Proofs.General.Scale.shareOf_unique
#print axioms Proofs.General.Scale.joined_rods_class_is_member
#print axioms Proofs.General.Scale.joined_rods_at_rest_iff
#print axioms Proofs.General.Scale.joined_rods_over_all_space
