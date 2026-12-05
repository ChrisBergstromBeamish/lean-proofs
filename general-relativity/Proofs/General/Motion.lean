import Mathlib
import Proofs.General.Scale
import Proofs.SR.FromConservation

/-!
# T1, M-2, M-4, T2 and M-6 · General/Motion: a distribution in motion, and the bodies' own motion

Module `Proofs.General.Motion` (LEAN-6B, Document 6, 3 December 2026). Imports Mathlib,
`Proofs.General.Scale` (B2 `faller_split_place`, B3 `free_amount_constant`, the bridge
`bridge_between_two_places`, `fallerF`, `fallerH`, `fdrIntegral`, `bridgeFactor`; through it
`Proofs.FieldEquations.SameClock` and `Proofs.General.CausalBoundary`) and
`Proofs.SR.FromConservation` (SR-1: `gam`, `gam_sq`, `gam_pos`, SR-L8 `moving_clock`). No existing
file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026): "Every lean proof must prove that it is general."

The author (25 November 2026, msg_606): "I think the cleanest bridge is to treat bodies in
motion with each other as bodies at rest in frames of motion that require the same net force as
it would be to create the motion described above."

The author (26 November 2026, msg_657): "The bridge is f dot dr and the energy required to go
from one frame of reference to another."

The author (2 December 2026, msg_1096): "Both using the same logic."

## The claims

* **T1, `free_amount_constant_from_conservation`** (BRIDGE_PROOF, steps D1 and D2; its section 8,
  T1). For every still clock rate, every path of a probe in free motion and every complete amount
  `M(t, μ)` of the closed system with the probe of rest amount `μ`: if the complete amount is the
  same at every moment of the path (A3.1) and its derivative in `μ` at zero is `γ f` at the probe's
  place (A3.2 with the class), then `γ f` is the same at every point of the path; with the clock
  step it gives B3's work step. So the work step that `free_amount_constant` and
  `bridge_between_two_places` carry as a hypothesis is DERIVED for an arrangement every part of
  which is still (every entry other than the probe's keeps its value in A's units at the order of
  the probe's rest amount; premise P6; a clock rate that does not change in time alone is not
  enough). `free_amount_constant_derived` and `bridge_between_two_places_derived` call B3 and the
  bridge's release at rest (`bridge_between_two_places_at_rest`) with the work step discharged by
  T1. Added by LEAN-6E after REV-10: `free_amount_constant_from_entries` writes the class into the
  hypotheses (the complete amount split into the probe's part and every other entry, every other
  entry with the same derivative in the probe's rest amount at zero at every point of the path);
  `bridge_between_two_places_derived_full` states the derived bridge for every starting energy
  factor and the release at rest with every conjunct of `bridge_between_two_places_at_rest`.
* **M-2, `free_amount_rate`.** For every clock rate `f(T, x)` with a derivative in the moment and
  the place, and every path of an observer in free motion on which the clock rate is not zero and
  the work step in its moving form holds: `d/dT (γ f) = γ ∂_T f`, and `d/dT ln(γ f) = ∂_T ln f`
  wherever `γ ≠ 0`.
  `free_amount_rate_still` is B3 obtained from it as its instance `∂_T f = 0`.
* **M-4, `moving_observer_reads`.** For every observer in any motion at a place, with velocity `u`
  relative to the observer on the platform there: its clock rate in A's units `f/γ` (SR-L8), the
  amount its law holds `γ m` (axiom A3, item 3, with `f/γ` the factor of an amount at rest with
  the platform, special relativity at a place, IMPORT CS-P11, reduced; and CB-L1's
  `lengthOf_between`, the bridge's step (ii)), its rulers along its motion (factor `γ`) and
  across it (none) (B2), meeting
  `f_P · m_P = 𝓜`; and, when its motion was produced by the f · dr of a free path from rest, its
  `γ` is the bridge's `Γ = exp(−W/C²)` (`bridge_between_two_places_derived`).
* **T2, `carrier_at_place`** (BRIDGE_PROOF Part C; its section 8, T2). At every moment, for every
  places `p` and `q` with `0 < f(T, q) ≤ f(T, p)` and every velocity `v` with
  `|v|² = C²(1 − (f_q/f_p)²)`: `F = (f_q/f_p)²`, the carrier's energy factor times `f_q` is `f_p`,
  and the three conclusions of B2 at `v` (the split, with the clock rate `√F = 1/Γ` of the
  observer on the platform in the carrier's time; `h v = Γ² v`; `h w = w` across). With a path
  at the moment, `√F = exp(W/C²)` (CB-L1). No free path, no work step and no still arrangement
  are used. `carrier_any_start` (added by LEAN-6E after REV-10) states T2's energy factor and
  rulers for a carrier that passes `p` with any energy factor `γ_P` (not the split, `√F` or the
  path): it covers every `f_q ≤ γ_P f_p`, so places with `f_q > f_p` too. The split, `√F` and the
  path for every `γ_P`: `carrier_any_start_split` (added after the review REV-12, at the end).
* **M-6, `torques_sum_zero` and `angular_momentum_conserved`.** For every number of bodies and
  every amount `B` of their places that is differentiable and unchanged by every common rotation of
  the places about every point, with the force on each body minus `C²` times the derivative of `B`
  at its place: the moments of the forces about every point add to zero; with `dp/dT = F` and each
  momentum along its body's velocity, the total angular momentum about every point is the same at
  every moment. The pattern of MV-4 and MV-5 (`forces_sum_zero`, `momentum_conserved`,
  FieldEquations/Moving.lean), for turning.

Every other theorem of the module is a step inside these (a lemma that serves a proof is a step
inside it).

## The class

Every real normed space of places (T1, M-2) or real inner-product space of places (M-4, T2; M-6 in a
complete one): the three distance coordinates of the documents are one instance, the specific case
the author allows. Every clock rate, every path, every moment, every velocity, every number of
bodies, every amount `B`. No body, centre, number of bodies, chosen clock, power, symmetry of an
arrangement or region named by `L` is in a hypothesis; there is no difference between inside and
outside `L`.

## Premises, with their labels

* A3.1 (the complete amount of the closed system is the same at every moment: `hcons`) and A3.2
  with the class (an entry enters A's amount at `f` times its reading; in an arrangement every part
  of which is still, the derivative of the complete amount in the probe's rest amount at zero is
  `γ f` at the probe's place: `hentry`): DEFINITION (axiom A3, items 1 and 2).
* The clock step `∇ₓf = g/C²` (`hstep`): DERIVED from A3.1 and A3.2 (CLOCKSTEP, CS-H; in the
  library `clockStep_from_conservation`, `Proofs\General\Clock.lean`, with `g = f·w`; premise 3,
  `ClockStepOn`, ConservationGeneral.lean:131).
* The work step in its moving form (`hwork` of M-2): UNTRACED for an arrangement that changes in
  time (BRIDGE_PROOF step D7; AUDIT-6-D, section 2.2; STUB-AT-ONCE). For an arrangement every part
  of which is still it is DERIVED (T1).
* The energy factor of a speed, `γ²(1 − |u|²/C²) = 1`: DERIVED in SR-1 on SR-1's anchors (`gam_sq`,
  `ob4_hypotheses_from_conservation`); special relativity at a place: IMPORT CS-P11, reduced by
  SR-L19 to its anchors. Its clock (SR-L8, `moving_clock`) and rulers (B2): the same labels.
* Conservation `f · m = 𝓜` (axiom A3, item 3): DEFINITION.
* M-6: forces as the derivative of an amount, `F_i = −C² ∂B/∂x_i` (`hF`): IMPORT (the author's
  msg_925, as in MV-4); `dp/dT = F` (`hp`): IMPORT (A4); each momentum along its body's velocity
  (`hpv`): UNTRACED (premise V, SR-L21 only); the amount at the moment `T` (`B T`): STUB-D5-2.
* Mathlib (mathematics): calculus, inner products, the exponential of a continuous linear map.

General relativity: no statement of it is a premise, and none is used or compared.

## What this module does not show

* The work step for an arrangement that changes in time (M-2's `hwork`): the term `γ ∂_T f dT` of
  BRIDGE_PROOF step D7 is the probe's exchange with the entries that change (Document 5,
  STUB-AT-ONCE). M-2 carries it as a labelled hypothesis.
* M-3 and M-5 (the clocks and rulers of a distribution in motion, and the curvature of a
  description with a term that joins the time and a place): not writable until that derivation
  exists (AUDIT-6-D, section 4, target 6).
* Which rulers `h` the places have, as lengths between places: the rods of the observers on
  platforms follow from f · dr through the bridge (`bridge_between_two_places`) for every family
  of observers in free motion with the bridge's speed and a time shared with the platforms
  (`joined_rods_from_bridge`: `h = 1 + (Γ² − 1) n n` along the family's motion `n`); which family
  carries one flat grid at a place, for an arbitrary distribution, is not yet understood
  (RULERS_FROM_CYCLES section 7, item 1; CHECK-DERIV section 5). At the centre of a body:
  The author (3 December 2026, msg_1227): "You can make a note that we have a manuscript in the works to explain this. We'll release the manuscript in the next 10 days."
  T2 and M-4 hold for every rulers.
* The route of both momenta from the Collapse and Granularity (the author's route, R-7): it lives in
  the collapse library; M-6 carries its imports as labelled hypotheses.
-/

open Filter Topology

namespace Proofs.General.Motion

open Proofs.FieldEquations
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.CausalBoundary
open Proofs.General.Scale
open Proofs.SR.FromConservation

/-! ## 1. T1: `γ f` is the same along a free path, from A3.1 and A3.2 -/

section T1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **T1. The free body's `e = γ f` is the same at every point of its path, from A3.1 and A3.2;
with the clock step this gives the work step** (BRIDGE_PROOF, steps D1 and D2).

For every real normed space `E` of places, every clock rate `f` of the place alone, every
acceleration `g` that holds an observer on a platform, every path `x` with velocity `x′` of a probe
in free motion with energy factor `γ`, every set `I` of the path's parameter containing `a`, and
every complete amount `M t μ` of the closed system at the point `t` of the path, with the probe of
rest amount `μ`:

* `hcons`: A3.1, the complete amount is the same at every point of the path, `M t μ = M a μ` for
  every `t ∈ I` and every `μ`: DEFINITION (axiom A3, item 1);
* `hentry`: A3.2 with the class, the derivative of the complete amount in the probe's rest amount
  at zero is `γ(t) f(x(t))`: DEFINITION (axiom A3, item 2: the probe's entry enters A's amount at
  `f` times its reading `γ μ`), with the class: **every part of the arrangement is still**, that is
  every entry other than the probe's keeps its value in A's units at the order of the probe's rest
  amount at every point of the path, so no other entry changes while the probe moves (premise P6
  of the clock-step derivation; "at every moment": STUB-AT-ONCE; BRIDGE_PROOF D1, CLOCKSTEP Step
  3). A clock rate that does not change in time is not enough for `hentry`: an arrangement whose
  clock rates stay the same while parts of it move (a body that turns, a steady current of energy)
  is not covered (REV-9, section 6). In this statement the class is carried by the form of
  `hentry` (the derivative is `γ f` with no term from the other entries);
  `free_amount_constant_from_entries` writes it as a hypothesis of its own.

Then (i) `γ(t) f(x(t)) = γ(a) f(x(a))` for every `t ∈ I`; and (ii) at every `s` where `I` is a
neighbourhood of `s`, with the velocity `x′(s)`, the clock step `∇f = g/C²` at `x(s)` (`hstep`:
DERIVED from A3.1 and A3.2, CLOCKSTEP_DERIVATION, CS-H; `clockStep_from_conservation`,
`Proofs\General\Clock.lean`) and `f(x(s)) ≠ 0` (mathematics): the work step
`dγ/ds = −γ g(x′)/(C² f)`, which is B3's `hwork`.

Class: every space of places, every clock rate of the place alone in an arrangement every part of
which is still, every free path, every probe; no arrangement is named. -/
theorem free_amount_constant_from_conservation (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ)
    (x x' : ℝ → E) (γ : ℝ → ℝ) (M : ℝ → ℝ → ℝ) (I : Set ℝ) (a : ℝ) (ha : a ∈ I)
    (hcons : ∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ)
    (hentry : ∀ t ∈ I, HasDerivAt (M t) (γ t * f (x t)) 0) :
    (∀ t ∈ I, γ t * f (x t) = γ a * f (x a)) ∧
      ∀ s : ℝ, I ∈ 𝓝 s → HasDerivAt x (x' s) s →
        HasFDerivAt f ((1 / C ^ 2) • g (x s)) (x s) → f (x s) ≠ 0 →
        HasDerivAt γ (-(γ s * (g (x s) (x' s) / (C ^ 2 * f (x s))))) s := by
  have he : ∀ t ∈ I, γ t * f (x t) = γ a * f (x a) := by
    intro t ht
    have e : M t = M a := funext (hcons t ht)
    have h1 : HasDerivAt (M a) (γ t * f (x t)) 0 := by
      rw [← e]
      exact hentry t ht
    exact h1.unique (hentry a ha)
  refine ⟨he, fun s hI hxs hstep hf => ?_⟩
  have hφ : HasDerivAt (fun t => f (x t)) (g (x s) (x' s) / C ^ 2) s := by
    have h := hstep.comp_hasDerivAt s hxs
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h.congr_deriv (by ring)
  have hev : (fun t => γ t) =ᶠ[𝓝 s] fun t => (γ a * f (x a)) * (f (x t))⁻¹ := by
    filter_upwards [hI, hφ.continuousAt.eventually_ne hf] with t ht hft
    rw [← he t ht]
    field_simp
  have hq := (hφ.inv hf).const_mul (γ a * f (x a))
  have hγs : γ s = (γ a * f (x a)) * (f (x s))⁻¹ := by
    rw [← he s (mem_of_mem_nhds hI)]
    field_simp
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hγs]
  by_cases hC : C = 0
  · simp [hC]
  · field_simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **T1 with the class written in the hypotheses** (REV-10, R10-07; added by LEAN-6E, 3 December
2026). For every type `E` of places, every clock rate `f` of the place alone, every
path `x` of a probe with energy factor `γ`, every set `I` of the path's parameter containing `a`,
every complete amount `M t μ` of the closed system at the point `t` of the path with the probe of
rest amount `μ`, every split of it into the probe's part `Probe t μ` and every other entry
`Rest t μ`, and every value `r`:

* `hsplit`: `M t μ = Probe t μ + Rest t μ` (A3.1, DEFINITION: every entry included once);
* `hcons`: the complete amount is the same at every point of the path, `M t μ = M a μ` (A3.1,
  DEFINITION);
* `hprobe`: the probe's part has the derivative `γ(t) f(x(t))` in the probe's rest amount at zero
  (A3.2, DEFINITION: the probe's entry enters A's amount at `f` times its reading `γ μ`);
* `hrest`: every other entry has the same derivative `r` in the probe's rest amount at zero at
  every point of the path (the class: every part of the arrangement is still, so no other entry
  changes while the probe moves; premise P6 of the clock-step derivation; "at every moment":
  STUB-AT-ONCE).

Then `γ(t) f(x(t)) = γ(a) f(x(a))` for every `t ∈ I`. T1 (`free_amount_constant_from_conservation`)
is the instance `Rest = 0`, whose `hentry` carries the class in its form. Class: every space of
places, every clock rate of the place alone, every path, every probe, every split of the complete
amount whose other entries meet `hrest`; no body, centre, number of bodies, chosen clock or region
is named. -/
theorem free_amount_constant_from_entries (f : E → ℝ) (x : ℝ → E) (γ : ℝ → ℝ)
    (M Probe Rest : ℝ → ℝ → ℝ) (I : Set ℝ) (a : ℝ) (ha : a ∈ I) (r : ℝ)
    (hsplit : ∀ t ∈ I, ∀ μ : ℝ, M t μ = Probe t μ + Rest t μ)
    (hcons : ∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ)
    (hprobe : ∀ t ∈ I, HasDerivAt (Probe t) (γ t * f (x t)) 0)
    (hrest : ∀ t ∈ I, HasDerivAt (Rest t) r 0) :
    ∀ t ∈ I, γ t * f (x t) = γ a * f (x a) := by
  intro t ht
  have hM : ∀ s ∈ I, HasDerivAt (M s) (γ s * f (x s) + r) 0 := by
    intro s hs
    have e : M s = fun μ => Probe s μ + Rest s μ := funext (hsplit s hs)
    rw [e]
    exact (hprobe s hs).add (hrest s hs)
  have e : M t = M a := funext (hcons t ht)
  have h1 := hM t ht
  rw [e] at h1
  have := h1.unique (hM a ha)
  linarith

/-- **B3 with the work step derived** (B3, `free_amount_constant`, called with its `hwork`
discharged by T1). The hypotheses of B3 except `hwork`, and in its place A3.1 (`hcons`) and A3.2
with the class (`hentry`) on a set `I` of the path's parameter that is a neighbourhood of every
point of `[a, b]` (`hI`, mathematics): `γ f` is the same at every point of the path. It covers
exactly the arrangements of T1: every part of the arrangement is still (every entry other than the
free body's keeps its value in A's units at the order of its rest amount; premise P6; "at every
moment": STUB-AT-ONCE); a clock rate that does not change in time alone is not enough. Labels as
in T1 and B3. -/
theorem free_amount_constant_derived (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (γ : ℝ → ℝ) (a b : ℝ) (M : ℝ → ℝ → ℝ) (I : Set ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / C ^ 2) • g (x s)) (x s))
    (hf : ∀ s ∈ Set.uIcc a b, f (x s) ≠ 0)
    (hI : ∀ s ∈ Set.uIcc a b, I ∈ 𝓝 s)
    (hcons : ∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ)
    (hentry : ∀ t ∈ I, HasDerivAt (M t) (γ t * f (x t)) 0) :
    ∀ s ∈ Set.uIcc a b, γ s * f (x s) = γ a * f (x a) :=
  free_amount_constant C f g x x' γ a b hx hstep hf fun s hs =>
    (free_amount_constant_from_conservation C f g x x' γ M I a
      (mem_of_mem_nhds (hI a Set.left_mem_uIcc)) hcons hentry).2 s (hI s hs) (hx s hs)
      (hstep s hs) (hf s hs)

end T1

section T1Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The bridge with the work step derived** (`bridge_between_two_places_at_rest`, the bridge's
instance for the release at rest, called with its `hwork` discharged by T1). The hypotheses and the
conclusions of the bridge as it was first stated, with conjunct (iii)'s work step replaced by A3.1
(`hcons`) and A3.2 with the class (`hentry`) for the observer in free motion let go at rest at `P`
(labels as in T1), on a set `I` of the path's parameter that is a neighbourhood of every point of
`[a, b]` (`hI`, mathematics). So the bridge stands on A3.1, A3.2 (DEFINITION), the clock step
(`hstep`: DERIVED from A3.1 and A3.2, CLOCKSTEP_DERIVATION, CS-H; `clockStep_from_conservation`,
`Proofs\General\Clock.lean`), conservation `f · m = 𝓜` (`hmP`, `hmQ`: DEFINITION) and special
relativity at a place (`γ_Q²(1 − |v_Q|²/C²) = 1`: DERIVED in SR-1 on its anchors; IMPORT CS-P11
reduced by SR-L19) only. Its conjunct (iii) covers exactly the arrangements of T1: every part of
the arrangement is still (premise P6; "at every moment": STUB-AT-ONCE); a clock rate that does not
change in time alone is not enough. Conjuncts (0), (i), (ii), (iv), (v) need only the clock rate of
the place alone. Class: as the bridge. Its conjunct (iii) states the release at rest only and
keeps `v_Q = 0 → h = 1`; `bridge_between_two_places_derived_full` states every starting energy
factor, `h = 1 ↔ W = 0` and `W ≤ 0`. -/
theorem bridge_between_two_places_derived (S : Setting) (f m : E → ℝ) (g : E → E →L[ℝ] ℝ)
    (x x' : ℝ → E) (a b : ℝ) (I : Set ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / S.c ^ 2) • g (x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (x s))
    (hk : ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (x s))) (Set.uIcc a b))
    (hmP : f (x a) * m (x a) = S.M) (hmQ : f (x b) * m (x b) = S.M)
    (hI : ∀ s ∈ Set.uIcc a b, I ∈ 𝓝 s) :
    bridgeFactor f (x a) (x b) = Real.exp (-fdrIntegral S.c f g x x' a b) ∧
      f (x b) / f (x a) = (bridgeFactor f (x a) (x b))⁻¹ ∧
      m (x b) / m (x a) = bridgeFactor f (x a) (x b) ∧
      (∀ R : E, bridgeFactor f (x a) R = bridgeFactor f (x a) (x b) * bridgeFactor f (x b) R) ∧
      (fdrIntegral S.c f g x x' a b = 0 ↔ f (x b) = f (x a)) ∧
      (fdrIntegral S.c f g x x' a b = 0 ↔ m (x b) = m (x a)) ∧
      ∀ (γ : ℝ → ℝ) (vQ : E) (M : ℝ → ℝ → ℝ), γ a = 1 →
        (∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ) →
        (∀ t ∈ I, HasDerivAt (M t) (γ t * f (x t)) 0) →
        γ b ^ 2 * (1 - ‖vQ‖ ^ 2 / S.c ^ 2) = 1 →
        γ b = bridgeFactor f (x a) (x b) ∧
          ‖vQ‖ ^ 2 = S.c ^ 2 * (1 - (bridgeFactor f (x a) (x b))⁻¹ ^ 2) ∧
          fallerH S.c vQ vQ = bridgeFactor f (x a) (x b) ^ 2 • vQ ∧
          (∀ w : E, inner ℝ vQ w = 0 → fallerH S.c vQ w = w) ∧
          (fdrIntegral S.c f g x x' a b = 0 ↔ vQ = 0) ∧
          (vQ = 0 → ∀ ξ : E, fallerH S.c vQ ξ = ξ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ :=
    bridge_between_two_places_at_rest S f m g x x' a b hx hstep hpos hk hmP hmQ
  refine ⟨h0, h1, h2, h3, h4, h5, fun γ vQ M hγ0 hcons hentry hγv => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := h6 γ vQ hγ0 (fun s hs =>
    (free_amount_constant_from_conservation S.c f g x x' γ M I a
      (mem_of_mem_nhds (hI a Set.left_mem_uIcc)) hcons hentry).2 s (hI s hs) (hx s hs)
      (hstep s hs) (hpos s hs).ne') hγv
  exact ⟨k1, k2, k3, k4, k5, fun hv0 => k6.mpr (k5.mpr hv0)⟩

/-- **The bridge with the work step derived, at full strength** (REV-10, R10-09; added by LEAN-6E,
3 December 2026). The hypotheses of `bridge_between_two_places_derived`, with the same labels:
`hx`, `hpos`, `hk`, `hI` mathematics; `hstep` DERIVED from A3.1 and A3.2 (CLOCKSTEP_DERIVATION,
CS-H; `clockStep_from_conservation`, `Proofs\General\Clock.lean`); `hmP`, `hmQ` DEFINITION (axiom
A3 item 3). Conclusions:

* (0), (i), (ii), (iv), (v) of `bridge_between_two_places`;
* (iii) for every observer in free motion with any energy factor `γ_P = γ(a)` at `P`, with A3.1
  (`hcons`) and A3.2 with the class (`hentry`; labels as in T1) in place of the work step, and the
  energy factor at `Q` that of its speed there (`γ(b)²(1 − |v_Q|²/C²) = 1`: DERIVED in SR-1 on its
  anchors, IMPORT CS-P11 reduced by SR-L19; a hypothesis here): `γ_Q = γ_P·Γ`,
  `|v_Q|² = C²(1 − (γ_PΓ)⁻²)`, `h v_Q = (γ_PΓ)² v_Q`, the rulers unchanged across the motion,
  `v_Q = 0 ↔ (γ_PΓ)² = 1`, and the rulers unchanged exactly when `v_Q = 0`;
* (iii) for the release at rest at `P` (`γ_P = 1`, `P`'s own units) with every conjunct of
  `bridge_between_two_places_at_rest`: `γ_Q = Γ`, `|v_Q|² = C²(1 − Γ⁻²)`, `h v_Q = Γ² v_Q`, the
  rulers unchanged across the motion, `W = 0 ↔ v_Q = 0`, the rulers unchanged exactly when
  `W = 0`, and `W ≤ 0`.

Part (iii) covers exactly the arrangements of T1: every part of the arrangement is still (premise
P6; "at every moment": STUB-AT-ONCE). It is not weaker than `bridge_between_two_places` or
`bridge_between_two_places_at_rest`: it states every conjunct of both, with the work step derived.
Class: every space of places, every clock rate and amount of the place alone, every path with a
velocity at each point, a positive clock rate and a continuous integrand, every place `R`, every
starting energy factor; no body, centre, number of bodies, chosen clock or region is named. -/
theorem bridge_between_two_places_derived_full (S : Setting) (f m : E → ℝ)
    (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ) (I : Set ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / S.c ^ 2) • g (x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (x s))
    (hk : ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (x s))) (Set.uIcc a b))
    (hmP : f (x a) * m (x a) = S.M) (hmQ : f (x b) * m (x b) = S.M)
    (hI : ∀ s ∈ Set.uIcc a b, I ∈ 𝓝 s) :
    bridgeFactor f (x a) (x b) = Real.exp (-fdrIntegral S.c f g x x' a b) ∧
      f (x b) / f (x a) = (bridgeFactor f (x a) (x b))⁻¹ ∧
      m (x b) / m (x a) = bridgeFactor f (x a) (x b) ∧
      (∀ R : E, bridgeFactor f (x a) R = bridgeFactor f (x a) (x b) * bridgeFactor f (x b) R) ∧
      (fdrIntegral S.c f g x x' a b = 0 ↔ f (x b) = f (x a)) ∧
      (fdrIntegral S.c f g x x' a b = 0 ↔ m (x b) = m (x a)) ∧
      (∀ (γ : ℝ → ℝ) (vQ : E) (M : ℝ → ℝ → ℝ),
        (∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ) →
        (∀ t ∈ I, HasDerivAt (M t) (γ t * f (x t)) 0) →
        γ b ^ 2 * (1 - ‖vQ‖ ^ 2 / S.c ^ 2) = 1 →
        γ b = γ a * bridgeFactor f (x a) (x b) ∧
          ‖vQ‖ ^ 2 = S.c ^ 2 * (1 - (γ a * bridgeFactor f (x a) (x b))⁻¹ ^ 2) ∧
          fallerH S.c vQ vQ = (γ a * bridgeFactor f (x a) (x b)) ^ 2 • vQ ∧
          (∀ w : E, inner ℝ vQ w = 0 → fallerH S.c vQ w = w) ∧
          (vQ = 0 ↔ (γ a * bridgeFactor f (x a) (x b)) ^ 2 = 1) ∧
          ((∀ ξ : E, fallerH S.c vQ ξ = ξ) ↔ vQ = 0)) ∧
      ∀ (γ : ℝ → ℝ) (vQ : E) (M : ℝ → ℝ → ℝ), γ a = 1 →
        (∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ) →
        (∀ t ∈ I, HasDerivAt (M t) (γ t * f (x t)) 0) →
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
  obtain ⟨-, -, -, -, -, -, h7⟩ :=
    bridge_between_two_places_at_rest S f m g x x' a b hx hstep hpos hk hmP hmQ
  have hf : ∀ s ∈ Set.uIcc a b, f (x s) ≠ 0 := fun s hs => (hpos s hs).ne'
  -- the work step from T1 on `[a, b]`, for every energy factor and complete amount
  have hwork : ∀ (γ : ℝ → ℝ) (M : ℝ → ℝ → ℝ), (∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ) →
      (∀ t ∈ I, HasDerivAt (M t) (γ t * f (x t)) 0) →
      ∀ s ∈ Set.uIcc a b,
        HasDerivAt γ (-(γ s * (g (x s) (x' s) / (S.c ^ 2 * f (x s))))) s :=
    fun γ M hcons hentry s hs => (free_amount_constant_from_conservation S.c f g x x' γ M I a
      (mem_of_mem_nhds (hI a Set.left_mem_uIcc)) hcons hentry).2 s (hI s hs) (hx s hs)
      (hstep s hs) (hf s hs)
  refine ⟨h0, h1, h2, h3, h4, h5, fun γ vQ M hcons hentry hγv => ?_,
    fun γ vQ M hγ0 hcons hentry hγv => ?_⟩
  · exact h6 γ vQ (hwork γ M hcons hentry) hγv
  · exact h7 γ vQ hγ0 (hwork γ M hcons hentry) hγv

end T1Bridge

/-! ## 2. M-2: the free body's amount while the distribution moves -/

section Rate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **M-2. A free body's amount of energy while the distribution moves: `d/dT ln(γ f) = ∂_T ln f`
along its path.**

For every real normed space `E` of places, every clock rate `f(T, x)` of moments and places with
its derivative in the moment `fT = ∂_T f`, every acceleration `g(T, x)` that holds an observer on a
platform, every set `I` of moments, and every path `x` with velocity `x′` of an observer in free
motion with energy factor `γ`:

* `hx`: the path has the velocity `x′`: mathematics;
* `hstep`: `f` has a derivative in the moment and the place at `(T, x(T))`, with the part in the
  moment `∂_T f` and the part in the place `∇ₓf = g/C²` (the clock step at each moment): the
  derivative is mathematics; the clock step at each moment is DERIVED from A3.1 and A3.2 at each
  moment (CLOCKSTEP, CS-H; the Lean statement read by REV-10, which found the balance assumed in
  the form `BalanceOn` and adds its derivation from A3.1, `clockStep_from_closed_total`; the
  derivation itself has no independent check on file; in the library
  `clockStep_from_conservation`, `Proofs\General\Clock.lean`, at every moment and place of its
  set);
* `hf`: the clock rate is not zero on the path: mathematics (every positive clock rate is in the
  class);
* `hwork`, **the work step in its moving form** (AUDIT-6-D, M-2 and section 2.2: the force acts on
  the amount as it is at that moment, `d ln γ = −g(dx)/(C² f) = −w(dx)/C²` along the path):
  UNTRACED for an arrangement that changes in time (SPEC P-12), carried here as an explicit
  hypothesis.

Then at every moment `T ∈ I`: `d/dT (γ f(T, x(T))) = γ ∂_T f`, and, wherever `γ(T) ≠ 0`,
`d/dT ln(γ f(T, x(T))) = ∂_T f / f = (∂_T ln f)(T, x(T))`. B3 is its instance `∂_T f = 0`
(`free_amount_rate_still`).

**How T1's derivation reads when the clock rate changes in time** (BRIDGE_PROOF step D7). A3.1
still gives `M(t, ·) = M(a, ·)` at every point of the path. But A3.2 with the class (`hentry`) no
longer holds in its form: when the arrangement changes, the derivative of the complete amount in
the probe's rest amount at zero is `γ f` at the probe's place plus the probe's exchange with the
entries that change, and by D7 `γ f` changes along the free path by `γ ∂_T f dT`, which is that
exchange. So the same derivation does not give M-2's hypothesis: with A3.1, `hwork` here holds
exactly when the exchange term changes at the rate `−γ ∂_T f`, and that term is not yet derived
(Document 5, STUB-AT-ONCE). The work step in its moving form stays a labelled UNTRACED hypothesis.

Class: every space of places, every clock rate with a derivative in the moment and the place at the
path's points, every free path, every moment; no arrangement is named. -/
theorem free_amount_rate (C : ℝ) (f fT : ℝ × E → ℝ) (g : ℝ × E → E →L[ℝ] ℝ)
    (x x' : ℝ → E) (γ : ℝ → ℝ) (I : Set ℝ)
    (hx : ∀ T ∈ I, HasDerivAt x (x' T) T)
    (hstep : ∀ T ∈ I, HasFDerivAt f (fT (T, x T) • ContinuousLinearMap.fst ℝ ℝ E +
        ((1 / C ^ 2) • g (T, x T)).comp (ContinuousLinearMap.snd ℝ ℝ E)) (T, x T))
    (hf : ∀ T ∈ I, f (T, x T) ≠ 0)
    (hwork : ∀ T ∈ I,
      HasDerivAt γ (-(γ T * (g (T, x T) (x' T) / (C ^ 2 * f (T, x T))))) T) :
    ∀ T ∈ I,
      HasDerivAt (fun T => γ T * f (T, x T)) (γ T * fT (T, x T)) T ∧
        (γ T ≠ 0 → HasDerivAt (fun T => Real.log (γ T * f (T, x T)))
          (fT (T, x T) / f (T, x T)) T) := by
  intro T hT
  have hpath : HasDerivAt (fun T => (T, x T)) ((1 : ℝ), x' T) T :=
    (hasDerivAt_id' T).prodMk (hx T hT)
  have hφ : HasDerivAt (fun T => f (T, x T)) (fT (T, x T) + g (T, x T) (x' T) / C ^ 2) T := by
    have h := (hstep T hT).comp_hasDerivAt T hpath
    refine h.congr_deriv ?_
    simp
    ring
  have hfT := hf T hT
  have hprod : HasDerivAt (fun T => γ T * f (T, x T)) (γ T * fT (T, x T)) T := by
    refine ((hwork T hT).mul hφ).congr_deriv ?_
    by_cases hC : C = 0
    · simp [hC]
    · field_simp
      ring
  refine ⟨hprod, fun hγ => ?_⟩
  refine (hprod.log (mul_ne_zero hγ hfT)).congr_deriv ?_
  field_simp

/-- **B3 as the instance `∂_T f = 0` of M-2.** The statement of B3 (`free_amount_constant`), with
its hypotheses and labels, obtained from M-2 (`free_amount_rate`) by the substitution
`f(T, x) = f(x)`, `∂_T f = 0`, `g(T, x) = g(x)`, and not from B3's own proof. -/
theorem free_amount_rate_still (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (γ : ℝ → ℝ) (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / C ^ 2) • g (x s)) (x s))
    (hf : ∀ s ∈ Set.uIcc a b, f (x s) ≠ 0)
    (hwork : ∀ s ∈ Set.uIcc a b,
      HasDerivAt γ (-(γ s * (g (x s) (x' s) / (C ^ 2 * f (x s))))) s) :
    ∀ s ∈ Set.uIcc a b, γ s * f (x s) = γ a * f (x a) := by
  have hrate := free_amount_rate C (fun p => f p.2) (fun _ => 0) (fun p => g p.2) x x' γ
    (Set.uIcc a b) hx (fun s hs => by
      have h : HasFDerivAt (fun p : ℝ × E => f p.2)
          (((1 / C ^ 2) • g (x s)).comp (ContinuousLinearMap.snd ℝ ℝ E)) (s, x s) :=
        (hstep s hs).comp (s, x s) hasFDerivAt_snd
      refine h.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro p
      simp) hf hwork
  intro s hs
  have hsub : Set.uIcc a s ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc_left hs
  have hd : ∀ y ∈ Set.uIcc a s, HasDerivAt (fun T => γ T * f (x T)) 0 y := by
    intro y hy
    have h := (hrate y (hsub hy)).1
    simpa using h
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hi
  linarith

end Rate

/-! ## 3. M-4: what an observer in any motion reads, and T2: the carrier at a place -/

section Reads

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The energy factor of the velocity `u`: `γ(u) = 1/√(1 − |u|²/C²)`, SR-1's `gam` with
`κ = 1/C²` at the speed `|u|`. A definition. -/
noncomputable def energyFactor (C : ℝ) (u : E) : ℝ := gam (1 / C ^ 2) ‖u‖

omit [InnerProductSpace ℝ E] in
/-- A step of M-4: the energy factor of a speed below `C`, its square against `F`, and its least
value. -/
theorem energyFactor_facts {C : ℝ} (hC : C ≠ 0) (u : E) (hu : ‖u‖ ^ 2 < C ^ 2) :
    1 / C ^ 2 * ‖u‖ ^ 2 < 1 ∧ 0 < energyFactor C u ∧
      energyFactor C u ^ 2 * fallerF C u = 1 ∧ 1 ≤ energyFactor C u := by
  have hC2 : 0 < C ^ 2 := by positivity
  have hk : 1 / C ^ 2 * ‖u‖ ^ 2 < 1 := by
    rw [one_div_mul_eq_div, div_lt_one hC2]
    exact hu
  have hsq := gam_sq hk
  have hF : fallerF C u = 1 - 1 / C ^ 2 * ‖u‖ ^ 2 := by
    unfold fallerF
    ring
  refine ⟨hk, gam_pos hk, by rw [hF]; exact hsq, ?_⟩
  unfold energyFactor gam
  have h0 : 0 < 1 - 1 / C ^ 2 * ‖u‖ ^ 2 := by linarith
  have hs : Real.sqrt (1 - 1 / C ^ 2 * ‖u‖ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have : 0 ≤ 1 / C ^ 2 * ‖u‖ ^ 2 := by positivity
    linarith
  rw [le_div_iff₀ (Real.sqrt_pos.2 h0), one_mul]
  exact hs

/-- **M-4. What an observer in any motion reads.**

For every real inner-product space `E` of places, every setting `S`, every moment and place, with
`fx` the clock rate (in A's units) of the observer on a platform at the place at that moment and
`mx` the amount its law holds, `fx · mx = 𝓜` (`hmx`: DEFINITION, axiom A3, item 3), and every
velocity `u` of the observer `P` relative to the observer on the platform there with `|u| < C`
(`hu`; P in free motion or pushed, any motion), with `γ = energyFactor S.c u` the energy factor of
its speed:

* the energy factor: `γ ≥ 1` and `γ² F = 1`, `F = 1 − |u|²/C²` (SR-1's `gam_sq`);
* its clock (SR-L8, `moving_clock`): while the platform's clock reads `τ`, P's clock reads `τ/γ`;
  so P's clock rate in A's units is `f_P = fx/γ`, with `0 < f_P ≤ fx`;
* the amount its law holds (axiom A3, item 3, read for P with its clock rate `f_P = fx/γ` as the
  factor that converts its reading into A's units: DEFINITION; that factor is the one for an amount
  at rest with the platform, which P reads at `γ` times the platform's reading: special relativity
  at a place, IMPORT CS-P11, reduced; for an energy at rest with P the factor is its energy factor
  `γ · fx`, not a conjunct here; and CB-L1's `lengthOf_between`, the bridge's step (ii)): every
  `m_P` with `f_P · m_P = 𝓜` is `m_P = γ · mx`, and the length of the amount it reads is `γ`
  times the platform's;
* its rulers (B2, `faller_split_place` at `−u`, read with the platform as the observer that keeps
  the clock `τ`: the observers at fixed `ξ` move at `u` relative to it, so they are P's family;
  `F` and `h` are the same at `u` and `−u`): the split of the step,
  `−C²τ² + |ξ + τu|² = −C²F (τ − u·ξ/(C²F))² + ξ·hξ`, in which P's clock rate is `√F = 1/γ` of the
  platform's; the ruler along its motion with the factor `γ` (`h u = γ² u`: a step of the grid
  along `u` reads `γ` times on P's rods); and the rulers across it unchanged (`h w = w` for
  `w ⟂ u`);
* `f_P = fx` exactly when `u = 0`;
* **The f · dr that produces P's motion (the author's hint of 25 November 2026)**: for every arrangement every part of which is
  still (as in T1) with clock rate `f₀`, `f₀ = fx` at P's place, and every path `y` from `y(a)`
  to P's place `y(b)` with the clock step (DERIVED from A3.1 and A3.2: CLOCKSTEP, CS-H;
  `clockStep_from_conservation`, `Proofs\General\Clock.lean`), a positive
  clock rate and a continuous integrand (mathematics), along which P was let go at rest at `y(a)` and moved in free
  motion (A3.1 and A3.2 with the class on a neighbourhood of the path's parameters: DEFINITION, as
  in T1), with the energy factor of its speed `u` at the end (`γ₀(b)²(1 − |u|²/C²) = 1`: DERIVED in
  SR-1; a hypothesis): `γ = Γ(y(a), y(b)) = exp(−W/C²)` (`bridge_between_two_places_derived`), so
  `f_P = fx²/f₀(y(a))` and every reading above holds with `γ = Γ`.

Class: every space of places, every moment, every clock rate and amount at the place, every
velocity below `C`; no arrangement is named in the pointwise conjuncts. -/
theorem moving_observer_reads (S : Setting) (fx mx : ℝ) (hfx : 0 < fx) (hmx : fx * mx = S.M)
    (u : E) (hu : ‖u‖ ^ 2 < S.c ^ 2) :
    1 ≤ energyFactor S.c u ∧ energyFactor S.c u ^ 2 * fallerF S.c u = 1 ∧
      (∀ τ : ℝ, energyFactor S.c u * (τ - 1 / S.c ^ 2 * ‖u‖ * (‖u‖ * τ)) =
        τ / energyFactor S.c u) ∧
      0 < fx / energyFactor S.c u ∧ fx / energyFactor S.c u ≤ fx ∧
      (∀ mP : ℝ, fx / energyFactor S.c u * mP = S.M →
        mP = energyFactor S.c u * mx ∧ lengthOf S mP = energyFactor S.c u * lengthOf S mx) ∧
      (∀ (τ : ℝ) (ξ : E), -(S.c ^ 2 * τ ^ 2) + ‖ξ + τ • u‖ ^ 2 =
        -(S.c ^ 2 * fallerF S.c u * (τ - inner ℝ u ξ / (S.c ^ 2 * fallerF S.c u)) ^ 2) +
          inner ℝ ξ (fallerH S.c u ξ)) ∧
      fallerF S.c (-u) = fallerF S.c u ∧ (∀ ξ : E, fallerH S.c (-u) ξ = fallerH S.c u ξ) ∧
      fallerH S.c u u = energyFactor S.c u ^ 2 • u ∧
      (∀ w : E, inner ℝ u w = 0 → fallerH S.c u w = w) ∧
      (u = 0 ↔ fx / energyFactor S.c u = fx) ∧
      ∀ (f₀ : E → ℝ) (g : E → E →L[ℝ] ℝ) (y y' : ℝ → E) (a b : ℝ) (I : Set ℝ)
        (γ₀ : ℝ → ℝ) (M : ℝ → ℝ → ℝ),
        (∀ s ∈ Set.uIcc a b, HasDerivAt y (y' s) s) →
        (∀ s ∈ Set.uIcc a b, HasFDerivAt f₀ ((1 / S.c ^ 2) • g (y s)) (y s)) →
        (∀ s ∈ Set.uIcc a b, 0 < f₀ (y s)) →
        ContinuousOn (fun s => g (y s) (y' s) / (S.c ^ 2 * f₀ (y s))) (Set.uIcc a b) →
        (∀ s ∈ Set.uIcc a b, I ∈ 𝓝 s) →
        f₀ (y b) = fx → γ₀ a = 1 →
        (∀ t ∈ I, ∀ μ : ℝ, M t μ = M a μ) →
        (∀ t ∈ I, HasDerivAt (M t) (γ₀ t * f₀ (y t)) 0) →
        γ₀ b ^ 2 * (1 - ‖u‖ ^ 2 / S.c ^ 2) = 1 →
        energyFactor S.c u = bridgeFactor f₀ (y a) (y b) ∧
          energyFactor S.c u = Real.exp (-fdrIntegral S.c f₀ g y y' a b) ∧
          fx / energyFactor S.c u = fx ^ 2 / f₀ (y a) := by
  have hc := S.hc
  have hC : S.c ≠ 0 := hc.ne'
  obtain ⟨hk, hγpos, hγF, hγ1⟩ := energyFactor_facts hC u hu
  set γ := energyFactor S.c u with hγdef
  have hFne : fallerF S.c u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hγF
    exact zero_ne_one hγF
  have hγsq : γ ^ 2 * (1 - 1 / S.c ^ 2 * ‖u‖ ^ 2) = 1 := gam_sq hk
  have hFn : fallerF S.c (-u) = fallerF S.c u := by
    unfold fallerF
    rw [norm_neg]
  have hHn : ∀ ξ : E, fallerH S.c (-u) ξ = fallerH S.c u ξ := by
    intro ξ
    unfold fallerH
    rw [hFn, inner_neg_left, neg_div, neg_smul, smul_neg, neg_neg]
  obtain ⟨hsplitn, -, -⟩ := faller_split_place hC (-u) (by rw [hFn]; exact hFne)
  have hsplit : ∀ (τ : ℝ) (ξ : E), -(S.c ^ 2 * τ ^ 2) + ‖ξ + τ • u‖ ^ 2 =
      -(S.c ^ 2 * fallerF S.c u * (τ - inner ℝ u ξ / (S.c ^ 2 * fallerF S.c u)) ^ 2) +
        inner ℝ ξ (fallerH S.c u ξ) := by
    intro τ ξ
    have e := hsplitn τ ξ
    rw [hFn, hHn, inner_neg_left, smul_neg, sub_neg_eq_add, neg_div, ← sub_eq_add_neg] at e
    exact e
  obtain ⟨-, halong, hacross⟩ := faller_split_place hC u hFne
  have hfP : 0 < fx / γ := div_pos hfx hγpos
  refine ⟨hγ1, hγF, fun τ => moving_clock γ (1 / S.c ^ 2) ‖u‖ τ hγsq, hfP, ?_, ?_, hsplit, hFn,
    hHn, ?_, hacross, ?_, ?_⟩
  · exact div_le_self hfx.le hγ1
  · intro mP hmP
    have hW : fx / γ / fx = Real.exp (-Real.log γ) := by
      rw [Real.exp_neg, Real.exp_log hγpos]
      field_simp
    obtain ⟨hlen, -, -⟩ := lengthOf_between S hmx hmP hW
    rw [neg_neg, Real.exp_log hγpos] at hlen
    refine ⟨?_, by rw [hlen, mul_comm]⟩
    have hfx0 := hfx.ne'
    have hγ0 := hγpos.ne'
    have e : fx / γ * mP = fx / γ * (γ * mx) := by
      rw [hmP, ← hmx]
      field_simp
    exact mul_left_cancel₀ hfP.ne' e
  · rw [halong]
    congr 1
    rw [← mul_eq_one_iff_inv_eq₀ hFne]
    rw [mul_comm]
    exact hγF
  · constructor
    · intro h0
      have : γ = 1 := by
        rw [hγdef]
        unfold energyFactor
        rw [h0, norm_zero, gam_zero]
      rw [this, div_one]
    · intro h1
      have hγe : γ = 1 := by
        have := (div_eq_iff hγpos.ne').mp h1
        nlinarith
      rw [hγe, one_pow, one_mul] at hγsq
      have hc2 : 1 / S.c ^ 2 ≠ 0 := by positivity
      have hn : ‖u‖ ^ 2 = 0 := by
        have : 1 / S.c ^ 2 * ‖u‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hc2
      rwa [sq_eq_zero_iff, norm_eq_zero] at hn
  · intro f₀ g y y' a b I γ₀ M hy hstep hpos hkc hI hfb hγ0 hcons hentry hγv
    have hm : ∀ z, 0 < f₀ z → f₀ z * (S.M / f₀ z) = S.M := fun z hz => by
      field_simp
    obtain ⟨hΓ, hi, -, -, -, -, h6⟩ := bridge_between_two_places_derived S f₀
      (fun z => S.M / f₀ z) g y y' a b I hy hstep hpos hkc
      (hm _ (hpos a Set.left_mem_uIcc)) (hm _ (hpos b Set.right_mem_uIcc)) hI
    obtain ⟨hγΓ, -, -, -, -, -⟩ := h6 γ₀ u M hγ0 hcons hentry hγv
    have hΓpos : 0 < bridgeFactor f₀ (y a) (y b) :=
      div_pos (hpos a Set.left_mem_uIcc) (hpos b Set.right_mem_uIcc)
    -- the two energy factors have the same square against `1 − |u|²/C²`, and both are positive
    have hγΓ' : γ = bridgeFactor f₀ (y a) (y b) := by
      have h1 : γ ^ 2 * (1 - ‖u‖ ^ 2 / S.c ^ 2) = 1 := by
        have e : 1 - ‖u‖ ^ 2 / S.c ^ 2 = 1 - 1 / S.c ^ 2 * ‖u‖ ^ 2 := by ring
        rw [e]
        exact hγsq
      have h2 : (bridgeFactor f₀ (y a) (y b)) ^ 2 * (1 - ‖u‖ ^ 2 / S.c ^ 2) = 1 := by
        rw [← hγΓ]
        exact hγv
      have hD : 1 - ‖u‖ ^ 2 / S.c ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact zero_ne_one h1
      have h3 : γ ^ 2 = (bridgeFactor f₀ (y a) (y b)) ^ 2 :=
        mul_right_cancel₀ hD (h1.trans h2.symm)
      exact (pow_left_inj₀ hγpos.le hΓpos.le two_ne_zero).mp h3
    refine ⟨hγΓ', hγΓ'.trans hΓ, ?_⟩
    rw [hγΓ']
    unfold bridgeFactor
    rw [hfb]
    have := (hpos a Set.left_mem_uIcc).ne'
    have := hfx.ne'
    field_simp

/-- **T2. The carrier at a place: the bridge at every moment** (BRIDGE_PROOF Part C, steps C1 to
C7; its section 8, T2).

For every real inner-product space `E` of places (the inner product at `q`: the carrier's own rods,
DEFINITION, own units SA-4), every setting `S`, every clock rate `f` of moments and places, every
moment `T`, every places `p` and `q` with `0 < f(T, q) ≤ f(T, p)` (mathematics), and every velocity
`v` of the carrier passing the observer on the platform at `q` with `|v|² = C²(1 − (f_q/f_p)²)`
(`hv`; every direction), with `Γ = f_p/f_q`:

* `F = 1 − |v|²/C² = (f_q/f_p)² = Γ⁻²`;
* the carrier's energy factor `(√F)⁻¹ = Γ` times `f_q` is `f_p`: it carries `p`'s energy factor
  (C2);
* the three conclusions of B2 (`faller_split_place`) at `v`: the split of the step, in which the
  clock rate of the observer on the platform at `q` in the carrier's time is `√F = 1/Γ` (C4); the
  rulers along the relative motion `h v = Γ² v`; and across it `h w = w` (C5 to C7);
* `√F = f_q/f_p = 1/Γ`;
* with any path at the moment `T` from `p` to `q` with the clock step at that moment (DERIVED from
  A3.1 and A3.2: CLOCKSTEP, CS-H; `clockStep_from_conservation`, `Proofs\General\Clock.lean`), a
  positive clock rate and a continuous integrand (mathematics):
  `√F = exp(W/C²)`, `W/C²` the integral of f · dr from `p` to `q` at that moment (CB-L1,
  `length_between_observers`).

No free path, no work step and no arrangement that does not change in time are used. Labels: the
reading of the carrier's energy (C1, C2) and of its clock and rods (C4 to C7) is special relativity
at a place (IMPORT CS-P11, reduced by SR-L18 and SR-L19 to their anchors) with A3.2 (DEFINITION);
the mathematics is B2's. Class: every space of places, every moment, every clock rate, every
direction, every places `p` and `q` whose clock rates are positive with `f_q ≤ f_p`: the carrier's
energy factor at `q`, `f_p/f_q`, is at least one, so `hv` holds only there; a carrier that passes
`p` with any energy factor `γ_P` is `carrier_any_start`. -/
theorem carrier_at_place (S : Setting) (f : ℝ × E → ℝ) (T : ℝ) (p q : E)
    (hq : 0 < f (T, q)) (hqp : f (T, q) ≤ f (T, p)) (v : E)
    (hv : ‖v‖ ^ 2 = S.c ^ 2 * (1 - (f (T, q) / f (T, p)) ^ 2)) :
    fallerF S.c v = (f (T, q) / f (T, p)) ^ 2 ∧
      (Real.sqrt (fallerF S.c v))⁻¹ * f (T, q) = f (T, p) ∧
      (∀ (τ : ℝ) (ξ : E), -(S.c ^ 2 * τ ^ 2) + ‖ξ - τ • v‖ ^ 2 =
        -(S.c ^ 2 * fallerF S.c v * (τ + inner ℝ v ξ / (S.c ^ 2 * fallerF S.c v)) ^ 2) +
          inner ℝ ξ (fallerH S.c v ξ)) ∧
      fallerH S.c v v = (f (T, p) / f (T, q)) ^ 2 • v ∧
      (∀ w : E, inner ℝ v w = 0 → fallerH S.c v w = w) ∧
      Real.sqrt (fallerF S.c v) = f (T, q) / f (T, p) ∧
      ∀ (g : ℝ × E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ), x a = p → x b = q →
        (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
        (∀ s ∈ Set.uIcc a b,
          HasFDerivAt (fun y => f (T, y)) ((1 / S.c ^ 2) • g (T, x s)) (x s)) →
        (∀ s ∈ Set.uIcc a b, 0 < f (T, x s)) →
        ContinuousOn (fun s => g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) (Set.uIcc a b) →
        Real.sqrt (fallerF S.c v) =
          Real.exp (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) := by
  have hc := S.hc
  have hC : S.c ≠ 0 := hc.ne'
  have hp : 0 < f (T, p) := lt_of_lt_of_le hq hqp
  have hr : 0 < f (T, q) / f (T, p) := div_pos hq hp
  have hF : fallerF S.c v = (f (T, q) / f (T, p)) ^ 2 := by
    unfold fallerF
    rw [hv]
    field_simp
    ring
  have hFne : fallerF S.c v ≠ 0 := by
    rw [hF]
    positivity
  have hsqrt : Real.sqrt (fallerF S.c v) = f (T, q) / f (T, p) := by
    rw [hF, Real.sqrt_sq hr.le]
  obtain ⟨hsplit, halong, hacross⟩ := faller_split_place hC v hFne
  refine ⟨hF, ?_, hsplit, ?_, hacross, hsqrt, ?_⟩
  · rw [hsqrt]
    field_simp
  · rw [halong, hF, ← inv_pow, inv_div]
  · intro g x x' a b hxa hxb hx hstep hpos hk
    -- CB-L1 at the moment `T`, with the amount each observer reads, `𝓜/f`, on the places where the
    -- clock rate is positive
    have hcb := length_between_observers S f (fun r => S.M / f r) g {r | 0 < f r}
      (fun r hr => by
        have : f r ≠ 0 := ne_of_gt hr
        field_simp) T x x' a b (hpos a Set.left_mem_uIcc) (hpos b Set.right_mem_uIcc) hx hstep
      hpos hk
    rw [hsqrt, ← hcb.1, hxa, hxb]

/-- **T2 for every starting energy factor: the carrier at a place** (REV-10, R10-11; added by
LEAN-6E, 3 December 2026). For every real inner-product space `E` of places, every setting `S`,
every value `f_p` of the clock rate at a place `p`, every value `f_q > 0` at a place `q`, every
energy factor `γ_P > 0` of a carrier as it passes `p`, with `f_q ≤ γ_P f_p` (mathematics), and
every velocity `v` of the carrier passing the observer on the platform at `q` with
`|v|² = C²(1 − (f_q/(γ_P f_p))²)` (`hv`; every direction):

* `F = 1 − |v|²/C² = (f_q/(γ_P f_p))²`;
* the carrier's energy factor `(√F)⁻¹` times `f_q` is `γ_P f_p`: it carries `γ_P f_p`, the value
  it had as it passed `p`;
* the rulers along the relative motion `h v = (γ_P f_p/f_q)² v`, and across it `h w = w` (B2,
  `faller_split_place`).

At `γ_P = 1`, with `f_p` and `f_q` the clock rates at `p` and `q` at the moment `T`, its four
conjuncts are conjuncts 1, 2, 4 and 5 of `carrier_at_place`; `carrier_at_place` is the instance
`γ_P = 1` of this form and `carrier_any_start_split`. This form covers `f_q > f_p` (every `γ_P`
with `γ_P f_p ≥ f_q`). Labels: the reading of the carrier's energy and of its rods is special
relativity at a place (IMPORT CS-P11, reduced by SR-L18 and SR-L19 to their anchors) with A3.2
(DEFINITION); `hq`, `hγ`, `hqp` mathematics; the mathematics is B2's. Class: every space of
places, every value of the clock rate at `p` and at `q` with `f_q ≤ γ_P f_p`, every starting
energy factor, every direction; no body, centre, number of bodies, chosen clock or region is
named. -/
theorem carrier_any_start (S : Setting) (fp fq γP : ℝ) (hq : 0 < fq) (hγ : 0 < γP)
    (hqp : fq ≤ γP * fp) (v : E) (hv : ‖v‖ ^ 2 = S.c ^ 2 * (1 - (fq / (γP * fp)) ^ 2)) :
    fallerF S.c v = (fq / (γP * fp)) ^ 2 ∧
      (Real.sqrt (fallerF S.c v))⁻¹ * fq = γP * fp ∧
      fallerH S.c v v = (γP * fp / fq) ^ 2 • v ∧
      (∀ w : E, inner ℝ v w = 0 → fallerH S.c v w = w) := by
  have hc := S.hc
  have hC : S.c ≠ 0 := hc.ne'
  have hp : 0 < γP * fp := lt_of_lt_of_le hq hqp
  have hr : 0 < fq / (γP * fp) := div_pos hq hp
  have hF : fallerF S.c v = (fq / (γP * fp)) ^ 2 := by
    unfold fallerF
    rw [hv]
    field_simp
    ring
  have hFne : fallerF S.c v ≠ 0 := by rw [hF]; positivity
  have hsqrt : Real.sqrt (fallerF S.c v) = fq / (γP * fp) := by rw [hF, Real.sqrt_sq hr.le]
  obtain ⟨-, halong, hacross⟩ := faller_split_place hC v hFne
  refine ⟨hF, ?_, ?_, hacross⟩
  · rw [hsqrt]
    field_simp
  · rw [halong, hF, ← inv_pow, inv_div]

end Reads

/-! ## 4. M-6: the moments of the forces add to zero, and angular momentum -/

section Turning

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The component on the pair of directions `a`, `b` of the moment `y ∧ F` of the vector `F` at the
arm `y`: `⟪a, y⟫⟪b, F⟫ − ⟪b, y⟫⟪a, F⟫`. With three distance coordinates and an orthonormal pair
`a`, `b`, it is the component of `y × F` along `a × b`. A definition. -/
def momentAB (a b y F : E) : ℝ := inner ℝ a y * inner ℝ b F - inner ℝ b y * inner ℝ a F

/-- The common rotation about the point `o` generated by the map `A`, through the parameter `t`:
`y ↦ o + exp(t A)(y − o)`. For a skew `A` (`⟪A y, z⟫ = −⟪y, A z⟫`) it keeps every distance and
fixes `o` (`rotAbout_dist`); in a space of finitely many distance coordinates every rotation that
is joined to the identity is of this form. A definition. -/
noncomputable def rotAbout (A : E →L[ℝ] E) (t : ℝ) (o y : E) : E :=
  o + NormedSpace.exp (t • A) (y - o)

/-- A step that reads the hypothesis of M-6: for a skew `A`, `rotAbout A t o` fixes `o` and keeps
every distance, `|rot y − rot z| = |y − z|` (mathematics). -/
theorem rotAbout_dist (A : E →L[ℝ] E) (hA : ∀ y z : E, inner ℝ (A y) z = -inner ℝ y (A z))
    (t : ℝ) (o y z : E) :
    rotAbout A t o o = o ∧ ‖rotAbout A t o y - rotAbout A t o z‖ = ‖y - z‖ := by
  refine ⟨by simp [rotAbout], ?_⟩
  have e : rotAbout A t o y - rotAbout A t o z = NormedSpace.exp (t • A) (y - z) := by
    simp only [rotAbout, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
  rw [e]
  set w := y - z
  have hself : ∀ q : E, inner ℝ (A q) q = 0 := by
    intro q
    have h1 := hA q q
    have h2 : inner ℝ q (A q) = inner ℝ (A q) q := real_inner_comm _ _
    linarith
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ‖NormedSpace.exp (s • A) w‖ ^ 2) 0 s := by
    intro s
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s w)
    have h2 := h1.norm_sq
    refine h2.congr_deriv ?_
    simp only [mul_apply_eq_comp, add_zero, map_zero]
    rw [real_inner_comm, hself]
    ring
  have hdiff : Differentiable ℝ (fun s : ℝ => ‖NormedSpace.exp (s • A) w‖ ^ 2) :=
    fun s => (hd s).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) t 0
  simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hc
  have hn : 0 ≤ ‖NormedSpace.exp (t • A) w‖ := norm_nonneg _
  nlinarith [norm_nonneg w, sq_nonneg (‖NormedSpace.exp (t • A) w‖ - ‖w‖),
    sq_nonneg (‖NormedSpace.exp (t • A) w‖ + ‖w‖)]

/-- **M-6 (i). The moments of the forces about every point add to zero.**

For every real complete inner-product space `E` of places (the three distance coordinates of the
documents are one instance), every number `n` of bodies, every amount `B` of their places (the
amount of the arrangement as one function of where the bodies are at one moment `T`; at `T`:
STUB-D5-2), every placing `P` of the bodies with the derivative `B′` of `B` at `P` (`hB`:
mathematics), and every forces `F`:

* `hrot`: `B` is unchanged by every common rotation of the places about every point,
  `B(o + exp(t A)(P_i − o)) = B(P)` for every skew `A`, every `t` and every point `o` (nothing
  outside the closed surface acts; the same reading as MV-4's common shift): the class;
* `hF`: the force on each body is minus `C²` times the derivative of `B` at its place,
  `⟪F_i, w⟫ = −C² ∂B/∂x_i (w)` for every direction `w`: IMPORT (forces as the derivative of an
  amount, the author's words of 30 November 2026, as in MV-4).

Then for every point `o` and every pair of directions `a`, `b`:
`Σ_i (⟪a, P_i − o⟫⟪b, F_i⟫ − ⟪b, P_i − o⟫⟪a, F_i⟫) = 0`, the `(a, b)` component of
`Σ_i (P_i − o) ∧ F_i`. With three distance coordinates these are the components of
`Σ_i (P_i − o) × F_i = 0`. Class: every number of bodies, every amount `B` with the rotation
property, every placing, at every strength; no body, centre or arrangement is named. -/
theorem torques_sum_zero {n : ℕ} (C : ℝ) (B : (Fin n → E) → ℝ) (P : Fin n → E)
    (B' : (Fin n → E) →L[ℝ] ℝ) (hB : HasFDerivAt B B' P)
    (hrot : ∀ A : E →L[ℝ] E, (∀ y z : E, inner ℝ (A y) z = -inner ℝ y (A z)) →
      ∀ (o : E) (t : ℝ), B (fun i => rotAbout A t o (P i)) = B P)
    (F : Fin n → E) (hF : ∀ (i : Fin n) (w : E), inner ℝ (F i) w = -(C ^ 2 * B' (Pi.single i w))) :
    ∀ o a b : E, ∑ i, momentAB a b (P i - o) (F i) = 0 := by
  intro o a b
  set A : E →L[ℝ] E := (innerSL ℝ a).smulRight b - (innerSL ℝ b).smulRight a with hAdef
  have hA : ∀ y, A y = inner ℝ a y • b - inner ℝ b y • a := by
    intro y
    simp [hAdef]
  have hskew : ∀ y z : E, inner ℝ (A y) z = -inner ℝ y (A z) := by
    intro y z
    rw [hA, hA, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm y b, real_inner_comm y a]
    ring
  have hcurve :
      HasDerivAt (fun t : ℝ => fun i => rotAbout A t o (P i)) (fun i => A (P i - o)) 0 := by
    rw [hasDerivAt_pi]
    intro i
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)).clm_apply
      (hasDerivAt_const (0 : ℝ) (P i - o))
    have h2 := h1.const_add o
    refine h2.congr_deriv ?_
    simp
  have hP0 : (fun i => rotAbout A 0 o (P i)) = P := by
    funext i
    simp [rotAbout]
  have hcomp : HasDerivAt (fun t : ℝ => B (fun i => rotAbout A t o (P i)))
      (B' (fun i => A (P i - o))) 0 := by
    have hB0 : HasFDerivAt B B' ((fun t : ℝ => fun i => rotAbout A t o (P i)) 0) := by
      simpa only [hP0] using hB
    exact hB0.comp_hasDerivAt 0 hcurve
  have hconst : HasDerivAt (fun t : ℝ => B (fun i => rotAbout A t o (P i))) 0 0 := by
    have : (fun t : ℝ => B (fun i => rotAbout A t o (P i))) = fun _ => B P :=
      funext fun t => hrot A hskew o t
    rw [this]
    exact hasDerivAt_const 0 (B P)
  have h0 : B' (fun i => A (P i - o)) = 0 := hcomp.unique hconst
  have hsplit : (fun i => A (P i - o)) = ∑ i, Pi.single i (A (P i - o)) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsplit, map_sum] at h0
  have hm : ∀ i, momentAB a b (P i - o) (F i) = inner ℝ (F i) (A (P i - o)) := by
    intro i
    rw [hA, inner_sub_right, real_inner_smul_right, real_inner_smul_right, momentAB,
      real_inner_comm (F i) b, real_inner_comm (F i) a]
  simp only [hm, hF]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, h0, mul_zero, neg_zero]

/-- **M-6 (ii). The total angular momentum about every point is the same at every moment.**

For every real complete inner-product space `E` of places, every number `n` of bodies with places
`x_i(T)`, velocities `v_i(T)`, momenta `p_i(T)` and forces `F_i(T)` at every moment `T`, every
amount `B(T, ·)` of the places at `T` with its derivative `B′(T)` at the places (`hB`:
mathematics):

* `hrot`: at every moment, `B(T, ·)` is unchanged by every common rotation of the places about every
  point (as in M-6 (i)): the class (the amount at the moment `T`: STUB-D5-2, as in M-6 (i));
* `hF`: the force on each body is minus `C²` times the derivative of `B(T, ·)` at its place: IMPORT
  (the author's words of 30 November 2026, as in MV-4);
* `hx`: the places have the velocities `v_i`: mathematics;
* `hp`: `dp_i/dT = F_i`: IMPORT (A4);
* `hpv`: each momentum is along its body's velocity, `p_i = μ v_i` for some number `μ` at each
  moment: UNTRACED (premise V, SR-L21 only).

Then for every point `o`, every pair of directions `a`, `b` and every moments `T₁`, `T₂`:
`J_ab(T₁) = J_ab(T₂)`, with `J_ab(T) = Σ_i (⟪a, x_i − o⟫⟪b, p_i⟫ − ⟪b, x_i − o⟫⟪a, p_i⟫)` the
`(a, b)` component of the total angular momentum `Σ_i (x_i − o) ∧ p_i` (with three distance
coordinates, of `Σ_i (x_i − o) × p_i`). The proof calls M-6 (i) at every moment. Class: every number
of bodies, every amount `B`, every motion; no body, centre or arrangement is named. -/
theorem angular_momentum_conserved {n : ℕ} (C : ℝ) (B : ℝ → (Fin n → E) → ℝ)
    (B' : ℝ → (Fin n → E) →L[ℝ] ℝ) (x v p F : Fin n → ℝ → E)
    (hB : ∀ T, HasFDerivAt (B T) (B' T) (fun i => x i T))
    (hrot : ∀ T, ∀ A : E →L[ℝ] E, (∀ y z : E, inner ℝ (A y) z = -inner ℝ y (A z)) →
      ∀ (o : E) (t : ℝ), B T (fun i => rotAbout A t o (x i T)) = B T (fun i => x i T))
    (hF : ∀ (T : ℝ) (i : Fin n) (w : E), inner ℝ (F i T) w = -(C ^ 2 * B' T (Pi.single i w)))
    (hx : ∀ i T, HasDerivAt (x i) (v i T) T)
    (hp : ∀ i T, HasDerivAt (p i) (F i T) T)
    (hpv : ∀ i T, ∃ μ : ℝ, p i T = μ • v i T) :
    ∀ (o a b : E) (T₁ T₂ : ℝ),
      ∑ i, momentAB a b (x i T₁ - o) (p i T₁) = ∑ i, momentAB a b (x i T₂ - o) (p i T₂) := by
  intro o a b T₁ T₂
  have hin : ∀ (c : E) (φ : ℝ → E) (φ' : E) (T : ℝ), HasDerivAt φ φ' T →
      HasDerivAt (fun T => inner ℝ c (φ T)) (inner ℝ c φ') T := by
    intro c φ φ' T h
    have := (innerSL ℝ c).hasFDerivAt.comp_hasDerivAt T h
    simp only [innerSL_apply_apply] at this
    exact this
  have hd : ∀ T, HasDerivAt (fun T => ∑ i, momentAB a b (x i T - o) (p i T)) 0 T := by
    intro T
    have hterm : ∀ i ∈ Finset.univ, HasDerivAt (fun T => momentAB a b (x i T - o) (p i T))
        (momentAB a b (v i T) (p i T) + momentAB a b (x i T - o) (F i T)) T := by
      intro i _
      have hxa := hin a _ _ T ((hx i T).sub_const o)
      have hxb := hin b _ _ T ((hx i T).sub_const o)
      have hpa := hin a _ _ T (hp i T)
      have hpb := hin b _ _ T (hp i T)
      refine ((hxa.mul hpb).sub (hxb.mul hpa)).congr_deriv ?_
      simp only [momentAB]
      ring
    have hsum := HasDerivAt.sum hterm
    have e : (∑ i ∈ Finset.univ, fun T => momentAB a b (x i T - o) (p i T)) =
        fun T => ∑ i, momentAB a b (x i T - o) (p i T) := by
      funext s
      simp [Finset.sum_apply]
    rw [e] at hsum
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i, momentAB a b (v i T) (p i T) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨μ, hμ⟩ := hpv i T
      rw [hμ, momentAB, real_inner_smul_right, real_inner_smul_right]
      ring
    have h2 := torques_sum_zero C (B T) (fun i => x i T) (B' T) (hB T) (hrot T)
      (fun i => F i T) (hF T) o a b
    rw [h1, h2, add_zero]
  have hdiff : Differentiable ℝ (fun T => ∑ i, momentAB a b (x i T - o) (p i T)) :=
    fun T => (hd T).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun T => (hd T).deriv) T₁ T₂

end Turning

end Proofs.General.Motion

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.Motion.free_amount_constant_from_conservation
#print axioms Proofs.General.Motion.free_amount_constant_from_entries
#print axioms Proofs.General.Motion.free_amount_constant_derived
#print axioms Proofs.General.Motion.bridge_between_two_places_derived
#print axioms Proofs.General.Motion.bridge_between_two_places_derived_full
#print axioms Proofs.General.Motion.free_amount_rate
#print axioms Proofs.General.Motion.free_amount_rate_still
#print axioms Proofs.General.Motion.energyFactor_facts
#print axioms Proofs.General.Motion.moving_observer_reads
#print axioms Proofs.General.Motion.carrier_at_place
#print axioms Proofs.General.Motion.carrier_any_start
#print axioms Proofs.General.Motion.rotAbout_dist
#print axioms Proofs.General.Motion.torques_sum_zero
#print axioms Proofs.General.Motion.angular_momentum_conserved

/-! ## Added 4 December 2026 (REV-12, R12-44): T2 for every starting energy factor, whole

Added at the end of the file, so that no line above moves. `carrier_any_start` states T2's energy
factor and rulers for a carrier that passes `p` with any energy factor `γ_P`; the statement below
states the conjuncts of `carrier_at_place` that it leaves out, for every `γ_P`. Its physics proof is
`BRIDGE_PROOF.md`, Part C and its section 8, T2.
-/

namespace Proofs.General.Motion

open Proofs.FieldEquations
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.CausalBoundary
open Proofs.General.Scale
open Proofs.SR.FromConservation

section ReadsAnyStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **T2 for every starting energy factor: the split, `√F` and the path** (REV-12, R12-44).

For every real inner-product space `E` of places, every setting `S`, every clock rate `f` of
moments and places, every moment `T`, every places `p` and `q`, every starting energy factor
`γ_P > 0` with `0 < f(T, q) ≤ γ_P f(T, p)` (`hq`, `hγ`, `hqp`: mathematics) and every velocity `v`
of the carrier passing the observer on the platform at `q` with
`|v|² = C²(1 − (f(T, q)/(γ_P f(T, p)))²)` (`hv`; every direction):

* the split of the step at `v` (B2, `faller_split_place`), in which the clock rate of the observer
  on the platform at `q` in the carrier's time is `√F`;
* `√F = f(T, q)/(γ_P f(T, p))`;
* along every path at the moment `T` from `p` to `q` with the clock step at that moment (DERIVED
  from A3.1 and A3.2: `clockStep_from_conservation`, `Proofs\General\Clock.lean`), a positive clock
  rate and a continuous integrand (mathematics): `γ_P · √F = exp(W/C²)`, `W/C²` the integral of
  f · dr from `p` to `q` at that moment (CB-L1, `length_between_observers`, with the amount `𝓜/f`
  of A3.3).

At `γ_P = 1` these are conjuncts 3, 6 and 7 of `carrier_at_place`, so `carrier_at_place` is the
instance `γ_P = 1` of `carrier_any_start` and this statement. Labels: the reading of the carrier's
clock and rods is special relativity at a place (IMPORT CS-P11, reduced by SR-L18 and SR-L19 to
their anchors) with A3.2 (DEFINITION); the mathematics is B2's. Class: every space of places, every
moment, every clock rate, every starting energy factor, every direction, every path at the moment;
no body, centre, number of bodies, chosen clock or region is named. Which of Einstein's objects it
tests: none. Gate: G1 Document 6, 3.3 (ii) (a carrier passing `p` with any energy factor); G2 not
`carrier_any_start` (it leaves these conjuncts out); G3 GENERAL; G4 to G6 pass; G7 optional
(R12-44: needed only where a page cites T2 for every starting energy factor); G8 N; G9
`BRIDGE_PROOF.md`, Part C. -/
theorem carrier_any_start_split (S : Setting) (f : ℝ × E → ℝ) (T : ℝ) (p q : E) (γP : ℝ)
    (hq : 0 < f (T, q)) (hγ : 0 < γP) (hqp : f (T, q) ≤ γP * f (T, p)) (v : E)
    (hv : ‖v‖ ^ 2 = S.c ^ 2 * (1 - (f (T, q) / (γP * f (T, p))) ^ 2)) :
    (∀ (τ : ℝ) (ξ : E), -(S.c ^ 2 * τ ^ 2) + ‖ξ - τ • v‖ ^ 2 =
        -(S.c ^ 2 * fallerF S.c v * (τ + inner ℝ v ξ / (S.c ^ 2 * fallerF S.c v)) ^ 2) +
          inner ℝ ξ (fallerH S.c v ξ)) ∧
      Real.sqrt (fallerF S.c v) = f (T, q) / (γP * f (T, p)) ∧
      ∀ (g : ℝ × E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ), x a = p → x b = q →
        (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
        (∀ s ∈ Set.uIcc a b,
          HasFDerivAt (fun y => f (T, y)) ((1 / S.c ^ 2) • g (T, x s)) (x s)) →
        (∀ s ∈ Set.uIcc a b, 0 < f (T, x s)) →
        ContinuousOn (fun s => g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) (Set.uIcc a b) →
        γP * Real.sqrt (fallerF S.c v) =
          Real.exp (∫ s in a..b, g (T, x s) (x' s) / (S.c ^ 2 * f (T, x s))) := by
  have hC : S.c ≠ 0 := S.hc.ne'
  obtain ⟨hF, -, -, -⟩ := carrier_any_start S (f (T, p)) (f (T, q)) γP hq hγ hqp v hv
  have hp : 0 < γP * f (T, p) := lt_of_lt_of_le hq hqp
  have hfp : 0 < f (T, p) := by
    by_contra h
    push Not at h
    have : γP * f (T, p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le h
    linarith
  have hr : 0 < f (T, q) / (γP * f (T, p)) := div_pos hq hp
  have hFne : fallerF S.c v ≠ 0 := by rw [hF]; positivity
  have hsqrt : Real.sqrt (fallerF S.c v) = f (T, q) / (γP * f (T, p)) := by
    rw [hF, Real.sqrt_sq hr.le]
  obtain ⟨hsplit, -, -⟩ := faller_split_place hC v hFne
  refine ⟨hsplit, hsqrt, ?_⟩
  intro g x x' a b hxa hxb hx hstep hpos hk
  have hcb := length_between_observers S f (fun r => S.M / f r) g {r | 0 < f r}
    (fun r hr => by
      have : f r ≠ 0 := ne_of_gt hr
      field_simp) T x x' a b (hpos a Set.left_mem_uIcc) (hpos b Set.right_mem_uIcc) hx hstep
    hpos hk
  rw [← hcb.1, hxa, hxb, hsqrt]
  field_simp

end ReadsAnyStart

end Proofs.General.Motion

#print axioms Proofs.General.Motion.carrier_any_start_split
