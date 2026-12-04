import Mathlib
import Proofs.HiddenStaticConstant.CountFromConservation
import Proofs.FieldEquations.Moving

/-!
# GEN-1 · O5 · ConservationGeneral: conservation for any arrangement and every moment

Module `Proofs.ConservationGeneral` (GEN-1, Part C: the obligation O5 of the audit AUDIT-G,
`reports/proofs/AUDIT-G.md`). Imports Mathlib, `Proofs.HiddenStaticConstant.CountFromConservation`
(the setting `Setting`, the radial definitions `CountCloses`, `ClockStep`, `LawOfGravity`,
`countRead`, `staticConstant`, and the results restated here) and `Proofs.FieldEquations.Moving`
(the grid `E3`, `gridDist`, `pointSum`, and the three published results of section 5).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`.

## The claim it carries

Axiom A3, item 3 (the definition every step of the documents uses) says: the amount of energy
that each observer's law of gravity holds, converted into the units of the observer A at infinite
distance, is the same number `𝓜` at every place. `CountCloses` (Basic.lean, line 85) writes it for
a round, still arrangement along the radius. Here it is written for any arrangement and every moment:

* `ConservedOn S f m D`: `f p * m p = 𝓜` at every moment and place `p = (T, x)` of a set `D`.

and the two results that carry the documents are restated in that form:

* `conservedOn_iff_law_holds_amountRead`: conserved on `D` exactly when every observer's law holds
  `𝓜/f` (replaces `countCloses_iff_law_holds_countRead`, Basic.lean line 198, for every
  arrangement);
* `static_conserved_only_without_gravity`: one fixed number `𝓜` in every observer's law, with the
  clock step `∇ₓf = g/C²` at every moment, on an open `D`, gives `f = 1` and `g = 0` at every
  moment and place of `D` (replaces `static_count_closes_only_without_gravity`,
  CountFromConservation.lean line 201); `static_conserved_spaceTime` adds the derivative in time:
  it is `0` there as well; `static_conserved_law_gives_no_acceleration`: with any law of gravity
  `Λ`, the law then gives no acceleration with the amount `𝓜` at any moment and place of `D`.

Section 3b gives the gradient identity for any arrangement and every moment: with the clock step,
`f·g = (C²/2)·∇ₓ(f²)` (`force_far_units_eq_grad_sq`). The radial instances first
written as section 4 (one round, still arrangement) are not general and are not in the library
(the author, msg_1199); section 4 now holds only the facts of the grid that section 5 uses.

Section 5 turns a finding of the audit into proved statements: the premises of the published
`several_bodies_clock` and `several_bodies_F` (SeveralBodies.lean, lines 206 and 222) and of
`sum_every_moment` (Moving.lean, line 60) can never all hold when the bodies at the place of
some body hold a positive total amount of energy (`total_pos_of_body_pos`: in particular when a
body with a positive amount shares its place with no negative amount). Those results are not
repaired here. Each asks for a real, nonzero clock rate at every place off the bodies; their own
conclusion makes `f^{n+1}` negative near such a body.

Why the general results here cannot be empty in the same way: every hypothesis of sections 1 to
3 is asked only at the moments and places of `D`, and `D` is any set (open where a derivative is
taken). Nothing asks for a clock rate at a moment or place outside `D`.

## The class it covers

Every clock rate `f : ℝ × E3 → ℝ` (a moment `T` and a place `x` of the grid `E3`), every amount
`m : ℝ × E3 → ℝ`, every set `D` of moments and places (open where a derivative is taken), every
acceleration `g : ℝ × E3 → (E3 →L[ℝ] ℝ)` that holds an observer on a platform, and every law of
gravity `Λ`: any function of the moment, the place and the amount. No body, centre, sum over
bodies, power, clock, number or region is named in a hypothesis of sections 1 to 3. No region is
named by `L`: the length `Setting.L = 2G𝓜/c²` appears in no statement of this module. The
restatement of the first result asks
`f ≠ 0` on `D` (a positive clock rate gives it); the restatement of the second asks no sign of
`f`.

## Premises, with their labels

* `Setting` (`G > 0`, `c > 0`, `𝓜 > 0`): DEFINITION (Basic.lean, D1).
* `ConservedOn`: DEFINITION. Axiom A3, item 3, with the conversion `f · E` into A's units that
  `toA` (Basic.lean, D3) writes; only its domain is widened, from `r > r₀` to any `D`.
* `amountRead S f p = 𝓜 / f p`: DEFINITION (Basic.lean, D4, at every moment and place).
* `ClockStepOn`: DERIVED from A3.1 and A3.2 (`clockStep_from_conservation`,
  `Proofs\General\Clock.lean`), with `g` read as `f` times the work reading `w` converted into A's
  units (`g = f·w`). Premise 3's clock step, `∇ₓf = g/C²`, as SeveralBodies.lean writes it at one
  moment, here at every moment and only on `D`. Reading `g` as the accelerometer reading laid on
  the grid's ruler along the force needs `h⁻¹(n, n) = f²`. The bridge gives the change of the
  rulers between any observers along their relative motion (`bridge_between_two_places`,
  `Proofs\General\Scale.lean`: the factor `γ_P·Γ`, `Γ = f_P/f_Q = exp(−W/C²)`, and none across
  it); `joined_rods_from_bridge` gives the rods of the observers on platforms,
  `h = 1 + (Γ² − 1) n n` along the motion `n` of a family of observers in free motion with the
  bridge's speed, wherever that family has a time shared with the platforms; with the observer at
  infinite distance as the reference (`Γ = 1/f`) and the family moving along the force,
  `h⁻¹(n, n) = f²` there (`joined_rods_inverse`).
  The author (3 December 2026, msg_1228): "We already showed this, it's just f dot dr."
  For the family along the force the shared time exists exactly where `|∇F_P|` is the same along
  every clock surface (LAW_DERIVATION D0-R); where it does not, which family carries one flat grid
  is not yet understood (RULERS_FROM_CYCLES section 7, item 1; CHECK-DERIV section 5). No
  statement here needs it.
* `ClockStepSpaceTime`: the same clock step, with `f` differentiable in the moment and the place
  together; no premise of this module fixes its derivative in time, which is carried as a free
  function `τ`.
* `LawOfGravityOn Λ m g D`: DEFINITION of the form only: the acceleration that holds the observer
  at `p` is what its law `Λ p` gives with the amount `m p` it holds. No form of `Λ` is assumed:
  not the inverse square, not a sum over bodies.
* Section 5 assumes nothing of its own: it takes the published premises as they are written and
  shows they cannot all hold.

General relativity: no statement of it is a premise, and none is used. This module concerns the
project's own definition of conservation.

## What this module does not show

* It does not derive `ConservedOn` from anything: it is axiom A3's definition. The theorems say
  what it is equivalent to, and what one fixed number in every law forces under it.
* It derives no form of the law of gravity for a general arrangement: `Λ` is arbitrary.
* Section 5 carries no claim of a document (G1): it is the record for taking `several_bodies_clock`,
  `several_bodies_F` and `sum_every_moment` out of the documents (the author, msg_1198 and msg_1199).
  It shows that the published premises cannot all hold; it proves nothing about what
  replaces their conclusion `f² = 1 − Σₐ 2G𝓜ₐ/(c²|x − xₐ|)` for an arrangement with a positive
  amount of energy, and it does not prove the converse (that the premises can be met when every
  such total is `≤ 0`).
-/

open Filter Topology

namespace Proofs.ConservationGeneral

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations

/-! ## 1. Definitions: any arrangement, every moment -/

/-- **Conservation, axiom A3 item 3, for any arrangement and every moment.** At every moment and
place `p = (T, x)` of `D`, the amount of energy `m p` that the law of gravity of the observer at
`p` holds, converted into the units of the observer A at infinite distance (`f p · m p`), is the
complete amount `𝓜`, the same for every observer. A definition only. -/
def ConservedOn (S : Setting) (f m : ℝ × E3 → ℝ) (D : Set (ℝ × E3)) : Prop :=
  ∀ p ∈ D, f p * m p = S.M

/-- The amount of energy as the observer at the moment and place `p` reads it: `𝓜 / f p`
(Basic.lean, D4, at every moment and place). -/
noncomputable def amountRead (S : Setting) (f : ℝ × E3 → ℝ) (p : ℝ × E3) : ℝ := S.M / f p

/-- **The clock step for any arrangement, at every moment**: at every moment and place
`p = (T, x)` of `D`, the clock rate at the moment `T`, as a function of the place, has the gradient
`g p / C²`, where `g p` is the acceleration that holds an observer on a platform at `p`. DERIVED
from A3.1 and A3.2 (`clockStep_from_conservation`, `Proofs\General\Clock.lean`) with `g` read as
`f` times the work reading `w` converted into A's units (`g = f·w`); reading `g` as the
accelerometer reading laid on the grid's ruler along the force needs `h⁻¹(n, n) = f²`, which holds
wherever the rods are those of `joined_rods_from_bridge` with the observer at infinite distance as
the reference and the family moving along the force (`joined_rods_inverse`; the module text above
says where that family has a shared time). A definition; the label is of its use as a
hypothesis. -/
def ClockStepOn (S : Setting) (f : ℝ × E3 → ℝ) (g : ℝ × E3 → E3 →L[ℝ] ℝ)
    (D : Set (ℝ × E3)) : Prop :=
  ∀ p ∈ D, HasFDerivAt (fun y : E3 => f (p.1, y)) ((1 / S.c ^ 2) • g p) p.2

/-- **The clock step written as a gradient in space and a derivative in time.** At every `p` of
`D`, `f` is differentiable in the moment and the place together; its gradient in space is
`g p / C²` and its derivative in time is `τ p`. No premise of this module fixes `τ`: it is a free
function. -/
def ClockStepSpaceTime (S : Setting) (f : ℝ × E3 → ℝ) (g : ℝ × E3 → E3 →L[ℝ] ℝ)
    (τ : ℝ × E3 → ℝ) (D : Set (ℝ × E3)) : Prop :=
  ∀ p ∈ D, HasFDerivAt f (τ p • ContinuousLinearMap.fst ℝ ℝ E3 +
    ((1 / S.c ^ 2) • g p).comp (ContinuousLinearMap.snd ℝ ℝ E3)) p

/-- **The law of gravity for any arrangement.** At every `p` of `D`, the acceleration `g p` that
holds an observer on a platform at `p` is what that observer's law `Λ p` gives with the amount of
energy `m p` it holds. `Λ` is any function of the moment, the place and the amount: no form of
the law is assumed. -/
def LawOfGravityOn (Λ : ℝ × E3 → ℝ → E3 →L[ℝ] ℝ) (m : ℝ × E3 → ℝ)
    (g : ℝ × E3 → E3 →L[ℝ] ℝ) (D : Set (ℝ × E3)) : Prop :=
  ∀ p ∈ D, g p = Λ p (m p)

/-! ## 2. Conserved exactly when every observer's law holds `𝓜/f` -/

/-- **Restatement of `countCloses_iff_law_holds_countRead` for any arrangement and every
moment.** If the clock rate is not zero at any moment and place of `D`, conservation on `D` holds
exactly when the law of gravity of the observer at every moment and place of `D` holds the amount
`𝓜/f` as that observer reads it. Any `f`, any `m`, any set `D`. -/
theorem conservedOn_iff_law_holds_amountRead (S : Setting) (f m : ℝ × E3 → ℝ)
    (D : Set (ℝ × E3)) (hf : ∀ p ∈ D, f p ≠ 0) :
    ConservedOn S f m D ↔ ∀ p ∈ D, m p = amountRead S f p := by
  constructor
  · intro h p hp
    unfold amountRead
    rw [eq_div_iff (hf p hp), mul_comm]
    exact h p hp
  · intro h p hp
    rw [h p hp]
    unfold amountRead
    field_simp [hf p hp]

/-! ## 3. One fixed number in every law: a clock rate of 1 and no force -/

/-- The slice of an open set of moments and places at the moment of `p` is a neighbourhood of
the place of `p`. -/
theorem eventually_slice_mem {D : Set (ℝ × E3)} (hD : IsOpen D) {p : ℝ × E3} (hp : p ∈ D) :
    ∀ᶠ y in 𝓝 p.2, ((p.1, y) : ℝ × E3) ∈ D := by
  have hc : Continuous fun y : E3 => ((p.1, y) : ℝ × E3) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hp)

/-- The slice of an open set of moments and places at the place of `p` is a neighbourhood of the
moment of `p`. -/
theorem eventually_time_slice_mem {D : Set (ℝ × E3)} (hD : IsOpen D) {p : ℝ × E3} (hp : p ∈ D) :
    ∀ᶠ t in 𝓝 p.1, ((t, p.2) : ℝ × E3) ∈ D := by
  have hc : Continuous fun t : ℝ => ((t, p.2) : ℝ × E3) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hp)

/-- **Restatement of `static_count_closes_only_without_gravity` for any arrangement and every
moment.** With one fixed number `𝓜` in the law of every observer, the clock step `∇ₓf = g/C²` at
every moment, and conservation, on an open set `D` of moments and places: the clock rate is `1`
and the acceleration that holds an observer on a platform is `0`, at every moment and place of
`D`. Any `f`, any `g`, any open `D`; no sign of `f` is assumed. -/
theorem static_conserved_only_without_gravity (S : Setting) (f : ℝ × E3 → ℝ)
    (g : ℝ × E3 → E3 →L[ℝ] ℝ) (D : Set (ℝ × E3)) (hD : IsOpen D)
    (hstep : ClockStepOn S f g D) (hcons : ConservedOn S f (fun _ => S.M) D) :
    ∀ p ∈ D, f p = 1 ∧ g p = 0 := by
  have hM := S.hM.ne'
  have hf1 : ∀ p ∈ D, f p = 1 := by
    intro p hp
    have h := hcons p hp
    have h2 : (f p - 1) * S.M = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hM
  intro p hp
  refine ⟨hf1 p hp, ?_⟩
  have hev : (fun y : E3 => f (p.1, y)) =ᶠ[𝓝 p.2] fun _ => 1 := by
    filter_upwards [eventually_slice_mem hD hp] with y hy using hf1 _ hy
  have h1 := (hstep p hp).congr_of_eventuallyEq hev.symm
  have h2 := h1.unique (hasFDerivAt_const (1 : ℝ) p.2)
  have hc : (1 / S.c ^ 2) ≠ 0 := by have := S.hc; positivity
  exact (smul_eq_zero.mp h2).resolve_left hc

/-- The clock step written as a gradient in space and a derivative in time gives the clock step
at every moment, and its derivative in time is `τ`. -/
theorem clockStepOn_of_spaceTime (S : Setting) (f : ℝ × E3 → ℝ) (g : ℝ × E3 → E3 →L[ℝ] ℝ)
    (τ : ℝ × E3 → ℝ) (D : Set (ℝ × E3)) (h : ClockStepSpaceTime S f g τ D) :
    ClockStepOn S f g D ∧ ∀ p ∈ D, HasDerivAt (fun t => f (t, p.2)) (τ p) p.1 := by
  constructor
  · intro p hp
    have hin : HasFDerivAt (fun y : E3 => ((p.1, y) : ℝ × E3))
        (ContinuousLinearMap.inr ℝ ℝ E3) p.2 := hasFDerivAt_prodMk_right p.1 p.2
    have h2 := (h p hp).comp p.2 hin
    have heq : (τ p • ContinuousLinearMap.fst ℝ ℝ E3 +
        ((1 / S.c ^ 2) • g p).comp (ContinuousLinearMap.snd ℝ ℝ E3)).comp
          (ContinuousLinearMap.inr ℝ ℝ E3) = (1 / S.c ^ 2) • g p := by
      ext v
      simp
    rw [heq] at h2
    exact h2
  · intro p hp
    have hin : HasFDerivAt (fun t : ℝ => ((t, p.2) : ℝ × E3))
        (ContinuousLinearMap.inl ℝ ℝ E3) p.1 := hasFDerivAt_prodMk_left p.1 p.2
    have h2 := ((h p hp).comp p.1 hin).hasDerivAt
    have heq : ((τ p • ContinuousLinearMap.fst ℝ ℝ E3 +
        ((1 / S.c ^ 2) • g p).comp (ContinuousLinearMap.snd ℝ ℝ E3)).comp
          (ContinuousLinearMap.inl ℝ ℝ E3)) 1 = τ p := by
      simp
    rw [heq] at h2
    exact h2

/-- **The same, with the clock step written as a gradient in space and a derivative in time.**
One fixed number `𝓜` in every law, the clock step in space and time, and conservation, on an open
`D`: at every moment and place of `D` the clock rate is `1`, the acceleration that holds an
observer on a platform is `0`, and the derivative of the clock rate in time is `0`. -/
theorem static_conserved_spaceTime (S : Setting) (f : ℝ × E3 → ℝ) (g : ℝ × E3 → E3 →L[ℝ] ℝ)
    (τ : ℝ × E3 → ℝ) (D : Set (ℝ × E3)) (hD : IsOpen D)
    (hstep : ClockStepSpaceTime S f g τ D) (hcons : ConservedOn S f (fun _ => S.M) D) :
    ∀ p ∈ D, f p = 1 ∧ g p = 0 ∧ τ p = 0 := by
  obtain ⟨hon, htime⟩ := clockStepOn_of_spaceTime S f g τ D hstep
  have h := static_conserved_only_without_gravity S f g D hD hon hcons
  intro p hp
  refine ⟨(h p hp).1, (h p hp).2, ?_⟩
  have hev : (fun t : ℝ => f (t, p.2)) =ᶠ[𝓝 p.1] fun _ => 1 := by
    filter_upwards [eventually_time_slice_mem hD hp] with t ht using (h _ ht).1
  have h1 := (htime p hp).congr_of_eventuallyEq hev.symm
  exact h1.unique (hasDerivAt_const p.1 (1 : ℝ))

/-- **One fixed number in every law, with any law of gravity.** With the clock step at every
moment, every observer's law `Λ` holding the one number `𝓜`, and conservation, on an open `D`:
the law gives no acceleration with the amount `𝓜` at any moment and place of `D`. Any law `Λ`,
any `f`, any `g`, any open `D`. So if the law gives a nonzero acceleration with the amount `𝓜` at
some moment and place of `D`, the clock step, one fixed number in every law and conservation
cannot all hold on `D`. -/
theorem static_conserved_law_gives_no_acceleration (S : Setting) (f : ℝ × E3 → ℝ)
    (g : ℝ × E3 → E3 →L[ℝ] ℝ) (Λ : ℝ × E3 → ℝ → E3 →L[ℝ] ℝ) (D : Set (ℝ × E3))
    (hD : IsOpen D) (hstep : ClockStepOn S f g D) (hlaw : LawOfGravityOn Λ (fun _ => S.M) g D)
    (hcons : ConservedOn S f (fun _ => S.M) D) :
    ∀ p ∈ D, Λ p S.M = 0 := by
  intro p hp
  rw [← hlaw p hp]
  exact (static_conserved_only_without_gravity S f g D hD hstep hcons p hp).2

/-! ## 3b. The gradient identity `f·g = (C²/2)·∇ₓ(f²)`, for any arrangement -/

/-- **The gradient identity `f·g = (C²/2)·∇ₓ(f²)`, for any arrangement and every moment** (the
review REV-7, scratch (3)). With the clock step `∇ₓf = g/C²` at every moment and place of any set
`D` (`ClockStepOn`: DERIVED from A3.1 and A3.2 with `g = f·w`, `clockStep_from_conservation`,
`Proofs\General\Clock.lean`): at every moment and place `p` of `D`, the square of the clock rate at
that moment, as a function of the place, has the gradient `(2/C²)·f·g`; that is,
`f·g = (C²/2)·∇ₓ(f²)`. Read with `g` the acceleration that holds the observer on a platform, `f·g`
is that acceleration in A's units (a reading, not part of the statement). No body, no centre, no
law of gravity and no sign of `f` is assumed. -/
theorem force_far_units_eq_grad_sq (S : Setting) (f : ℝ × E3 → ℝ) (g : ℝ × E3 → E3 →L[ℝ] ℝ)
    (D : Set (ℝ × E3)) (hstep : ClockStepOn S f g D) :
    ∀ p ∈ D, HasFDerivAt (fun y => f (p.1, y) ^ 2) ((2 / S.c ^ 2) • (f p • g p)) p.2 := by
  intro p hp
  have h := (hstep p hp).pow 2
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring

/-! ## 4. Facts of the grid that section 5 uses -/

/-- A direction of the grid, for the ray from a centre. -/
def rayDir : E3 := ![1, 0, 0]

/-- The distance from the centre `X₀` along the ray: `|X₀ + r e − X₀| = |r|`. -/
theorem gridDist_ray (X₀ : E3) (r : ℝ) : gridDist (X₀ + r • rayDir) X₀ = |r| := by
  unfold gridDist rayDir
  simp [Fin.sum_univ_three]
  exact Real.sqrt_sq_eq_abs r

theorem gridDist_self (X₀ : E3) : gridDist X₀ X₀ = 0 := by
  unfold gridDist
  simp

theorem continuous_gridDist (X₀ : E3) : Continuous fun y : E3 => gridDist y X₀ := by
  unfold gridDist
  fun_prop

/-! ## 5. Three published premises that can never be met -/

/-- If the coefficients `kₐ` of the bodies at the place of the body `b` add up to a positive
number, the sum `1 − Σₐ kₐ/|x − xₐ|` is negative at some place off the bodies (on a ray from the
place of `b`, close to it). Any number of bodies, any coefficients, any places. -/
theorem pointSum_neg_somewhere {ι : Type*} [Fintype ι] (k : ι → ℝ) (X : ι → E3) (b : ι)
    (hb : 0 < ∑ a ∈ Finset.univ.filter (fun a => X a = X b), k a) :
    ∃ x, (∀ a, x ≠ X a) ∧ pointSum k X x < 0 := by
  classical
  set p := X b with hp
  set tot := ∑ a ∈ Finset.univ.filter (fun a => X a = p), k a with htot_def
  let ray : ℝ → E3 := fun t => p + t • rayDir
  have hray_cont : Continuous ray := by fun_prop
  have hray0 : ray 0 = p := by simp [ray]
  let R : ℝ → ℝ := fun t =>
    ∑ a ∈ Finset.univ.filter (fun a => ¬ X a = p), k a / gridDist (ray t) (X a)
  have hR : Tendsto R (𝓝 0) (𝓝 (R 0)) := by
    apply tendsto_finsetSum
    intro a ha
    have hne : X a ≠ p := (Finset.mem_filter.mp ha).2
    have hpos : gridDist (ray 0) (X a) ≠ 0 := by
      rw [hray0]
      exact (gridDist_pos p (X a) (Ne.symm hne)).ne'
    have hg : Continuous fun t => gridDist (ray t) (X a) :=
      (continuous_gridDist (X a)).comp hray_cont
    exact (continuous_const.continuousAt.div hg.continuousAt hpos)
  have hinv : Tendsto (fun t : ℝ => tot / t) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop hb
    simpa [div_eq_mul_inv] using this
  have htot : Tendsto (fun t => tot / t + R t) (𝓝[>] 0) atTop :=
    hinv.atTop_add (hR.mono_left nhdsWithin_le_nhds)
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < tot / t + R t := htot.eventually_gt_atTop 1
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, ¬ X a = p → ray t ≠ X a := by
    rw [Filter.eventually_all]
    intro a
    by_cases ha : X a = p
    · exact Filter.Eventually.of_forall fun t h => absurd ha h
    · have hlim : Tendsto ray (𝓝 0) (𝓝 p) := by
        have := hray_cont.tendsto 0
        rwa [hray0] at this
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ray t ≠ X a :=
        hlim.eventually (isOpen_ne.mem_nhds (Ne.symm ha))
      exact (h1.filter_mono nhdsWithin_le_nhds).mono fun t ht _ => ht
  obtain ⟨t, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  have hdp : gridDist (ray t) p = t := by
    simp only [ray]
    rw [gridDist_ray, abs_of_pos h2]
  refine ⟨ray t, ?_, ?_⟩
  · intro a
    by_cases ha : X a = p
    · rw [ha]
      intro h
      rw [h, gridDist_self] at hdp
      linarith
    · exact h3 a ha
  · unfold pointSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => X a = p)]
    have hA : ∑ a ∈ Finset.univ.filter (fun a => X a = p), k a / gridDist (ray t) (X a) =
        tot / t := by
      rw [htot_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2, hdp]
    rw [hA]
    have : R t = ∑ a ∈ Finset.univ.filter (fun a => ¬ X a = p),
        k a / gridDist (ray t) (X a) := rfl
    linarith

/-- **The premises of `several_bodies_clock` can never be met** when the bodies at the place of
some body hold a positive total amount of energy: when the products `G 𝓜ₐ` of the bodies at the
place of the body `b` add up to a positive number (for `G > 0`: when their amounts `𝓜ₐ` add up to
a positive number), no clock rate `f` and no acceleration `g` satisfy all four of its
premises (`f ≠ 0` at every place off the bodies, the clock step there, the law holding `𝓜ₐ/fⁿ`
there, and `f → 1` at infinite distance). For every power `n`, every number of bodies, every
place of each. Why: by `several_bodies_clock` itself, `f^{n+1} = 1 − Σₐ (n+1)G𝓜ₐ/(c²|x − xₐ|)`
off the bodies, which is negative at some place near the body `b`
(`pointSum_neg_somewhere`); but `f` is continuous and never zero on the places off the bodies,
which are connected, and `f → 1`, so `f > 0` there and `f^{n+1} > 0`. At the power 1 these are the
premises of `several_bodies_F` (SeveralBodies.lean, line 222). -/
theorem several_bodies_clock_premises_unmet {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0)
    (n : ℕ) (Mₐ : ι → ℝ) (X : ι → E3) (b : ι)
    (hb : 0 < ∑ a ∈ Finset.univ.filter (fun a => X a = X b), G * Mₐ a) :
    ¬ ∃ (f : E3 → ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      (∀ x, (∀ a, x ≠ X a) → f x ≠ 0) ∧
      (∀ x, (∀ a, x ≠ X a) → HasFDerivAt f ((1 / c ^ 2) • gHold x) x) ∧
      (∀ x, (∀ a, x ≠ X a) → gHold x = (1 / f x ^ n) •
        ∑ a, (G * Mₐ a / gridDist x (X a) ^ 3) •
          ∑ i, (x i - X a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) ∧
      Tendsto f (cocompact E3) (𝓝 1) := by
  classical
  rintro ⟨f, gHold, hpos, hstep, hlaw, hfar⟩
  have hsum := several_bodies_clock c G hc n Mₐ X f gHold hpos hstep hlaw hfar
  set U : Set E3 := (Set.range X)ᶜ with hUdef
  have hmem : ∀ y, y ∈ U ↔ ∀ a, y ≠ X a := by
    intro y
    simp only [hUdef, Set.mem_compl_iff, Set.mem_range, not_exists]
    exact forall_congr' fun a => ne_comm
  have hrank : 1 < Module.rank ℝ E3 := by rw [rank_fin_fun]; norm_num
  have hUc : IsPreconnected U :=
    ((Set.countable_range X).isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  have hcont : ContinuousOn f U := fun y hy =>
    (hstep y ((hmem y).mp hy)).continuousAt.continuousWithinAt
  have hUcc : U ∈ cocompact E3 := (Set.finite_range X).isCompact.compl_mem_cocompact
  obtain ⟨y, hyU, hy⟩ : ∃ y ∈ U, 0 < f y := by
    have hev : ∀ᶠ z in cocompact E3, z ∈ U ∧ 0 < f z :=
      Filter.inter_mem hUcc (hfar.eventually (lt_mem_nhds one_pos))
    obtain ⟨z, hz⟩ := hev.exists
    exact ⟨z, hz.1, hz.2⟩
  have hfpos : ∀ z ∈ U, 0 < f z := by
    intro z hz
    by_contra hneg
    have hz0 : f z < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hpos z ((hmem z).mp hz))
    obtain ⟨w, hwU, hw⟩ := hUc.intermediate_value hz hyU hcont ⟨hz0.le, hy.le⟩
    exact hpos w ((hmem w).mp hwU) hw
  have hb' : 0 < ∑ a ∈ Finset.univ.filter (fun a => X a = X b),
      ((n : ℝ) + 1) * G * Mₐ a / c ^ 2 := by
    have hc2 : 0 < c ^ 2 := by positivity
    have : ∑ a ∈ Finset.univ.filter (fun a => X a = X b), ((n : ℝ) + 1) * G * Mₐ a / c ^ 2 =
        ((n : ℝ) + 1) / c ^ 2 * ∑ a ∈ Finset.univ.filter (fun a => X a = X b), G * Mₐ a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [this]
    have : 0 < ((n : ℝ) + 1) / c ^ 2 := by positivity
    positivity
  obtain ⟨x, hx, hneg⟩ := pointSum_neg_somewhere _ X b hb'
  have h1 := hsum x hx
  have h2 := pow_pos (hfpos x ((hmem x).mpr hx)) (n + 1)
  linarith

/-- **The premises of `sum_every_moment` can never be met** when, at some moment `T₀`, the
amounts `G 𝓜ₐ(T₀)` of the bodies at the place of the body `b` add up to a positive number: at
that moment they are the premises of `several_bodies_F`, which are those of
`several_bodies_clock` at the power 1. -/
theorem sum_every_moment_premises_unmet {ι : Type*} [Fintype ι] (c G : ℝ) (hc : c ≠ 0)
    (M : ℝ → ι → ℝ) (X : ℝ → ι → E3) (T₀ : ℝ) (b : ι)
    (hb : 0 < ∑ a ∈ Finset.univ.filter (fun a => X T₀ a = X T₀ b), G * M T₀ a) :
    ¬ ∃ (f : ℝ → E3 → ℝ) (gHold : ℝ → E3 → E3 →L[ℝ] ℝ),
      (∀ T x, (∀ a, x ≠ X T a) → f T x ≠ 0) ∧ Premise6Law c G M X f gHold ∧
      ∀ T, Tendsto (f T) (cocompact E3) (𝓝 1) := by
  rintro ⟨f, gHold, hpos, h6, hfar⟩
  exact several_bodies_clock_premises_unmet c G hc 1 (M T₀) (X T₀) b hb
    ⟨f T₀, gHold T₀, hpos T₀, fun x hx => (h6 T₀ x hx).1, fun x hx => (h6 T₀ x hx).2, hfar T₀⟩

/-- A body with a positive amount of energy, at a place where no body holds a negative amount,
meets the condition of the three results above. -/
theorem total_pos_of_body_pos {ι : Type*} [Fintype ι] (G : ℝ) (hG : 0 < G) (Mₐ : ι → ℝ)
    (X : ι → E3) (b : ι) (hb : 0 < Mₐ b) (hothers : ∀ a, X a = X b → 0 ≤ Mₐ a) :
    0 < ∑ a ∈ Finset.univ.filter (fun a => X a = X b), G * Mₐ a := by
  classical
  have hmem : b ∈ Finset.univ.filter (fun a => X a = X b) := by simp
  calc (0 : ℝ) < G * Mₐ b := mul_pos hG hb
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a => X a = X b), G * Mₐ a :=
      Finset.single_le_sum (f := fun a => G * Mₐ a)
        (fun a ha => mul_nonneg hG.le (hothers a (Finset.mem_filter.mp ha).2)) hmem

/-! ## Axioms -/

#print axioms conservedOn_iff_law_holds_amountRead
#print axioms eventually_slice_mem
#print axioms eventually_time_slice_mem
#print axioms static_conserved_only_without_gravity
#print axioms clockStepOn_of_spaceTime
#print axioms static_conserved_spaceTime
#print axioms static_conserved_law_gives_no_acceleration
#print axioms force_far_units_eq_grad_sq
#print axioms gridDist_ray
#print axioms gridDist_self
#print axioms continuous_gridDist
#print axioms pointSum_neg_somewhere
#print axioms several_bodies_clock_premises_unmet
#print axioms sum_every_moment_premises_unmet
#print axioms total_pos_of_body_pos

end Proofs.ConservationGeneral
