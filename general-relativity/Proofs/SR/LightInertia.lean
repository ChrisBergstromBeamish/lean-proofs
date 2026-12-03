import Mathlib

/-!
# Does energy carry inertia? The photon, and light held in a box

Module `Proofs.SR.LightInertia` (LI-1 to LI-3). Imports Mathlib only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (1 December 2026, msg_1008), word for word: "My guess (which we should verify with
lean) is that (a) energy has a mass equivalent. (A) inertia is a property of mass, and mass has
inertia. Therefore energy has inertia. But, I'm not sure. Do photon's have inertia? The easiest
way to settle it is to see if photos (which are pure energy)) have inertia." And: "Mass is another
"red flag word". In our Physics, mass doesn't actually exist."

The published page *What "mass" is made of* (Attributes, 27 November 2026) states, in prose: an
isolated photon has every store empty on all seven spaces and no proper time, and carries energy
and momentum; "Equal opposite light inputs of total energy U held between mirrors give the closed
box additional rest energy U, low-speed inertia U/c²". This module states that in math.

**The premises (the prose is narrative only, msg_993).**
* The relation of energy `H`, momentum `P` and rest energy `E₀` at one place, `H² − C²P² = E₀²`
  (SR-1's `rest_energy_relation`, from the conservation laws with the frame-independence axiom;
  secondary axiom SA-5, special relativity at one place, now a theorem).
* Light read at one place moves at `C` (SA-6, local; msg_1004), and its energy read from a frame
  moving along its line at `V` is the energy times `γ (1 ± V / C)` (the Doppler factor, special
  relativity at one place, SA-5).

**What is proved.**
* LI-1 `photon_momentum`: with no rest energy (`E₀ = 0`, an isolated photon), `|P| = H / C`: light
  carries momentum `H / C` and no rest energy.
* LI-2 `light_box_momentum`: two equal light inputs of total energy `U` moving opposite ways, read
  from a frame in which their box moves at `V`: total energy `γ U` and total momentum `γ U V / C²`.
* LI-3 `light_box_inertia` (the headline): the box's added momentum is `(U / C²) · γ V`, that of a
  rest energy `U`: light held in a box adds `U / C²` to the box's resistance to a push at low speed.

**What it settles (msg_1008).** Energy that is HELD (light in a box; any store running on its
centre's own clock) adds its energy over `C²` to the resistance to a push. Free light carries
momentum `H / C` and has no rest energy and no store of its own: it is not pushed to a different
speed, and it has no inertia of its own at rest. In the documents' words, inertia belongs to the
stores and the clock coupling, not to a separate thing called "mass".
-/

namespace Proofs.SR.LightInertia

/-- LI-1. With no rest energy, the momentum of light is its energy over `C`. -/
theorem photon_momentum (C H P : ℝ) (hC : 0 < C) (hH : 0 ≤ H)
    (h : H ^ 2 - C ^ 2 * P ^ 2 = 0) : |P| = H / C := by
  have h1 : (C * |P|) ^ 2 = H ^ 2 := by
    rw [mul_pow, sq_abs]; linarith
  have h2 : C * |P| = H := by
    have hCP : 0 ≤ C * |P| := by positivity
    nlinarith [sq_nonneg (C * |P| - H), sq_nonneg (C * |P| + H)]
  field_simp
  linarith

/-- LI-2. Two equal light inputs of total energy `U`, moving opposite ways along one line, read
from a frame in which their box moves at `V` (Doppler factors `γ (1 ± V / C)`): total energy
`γ U`, total momentum `γ U V / C²`. -/
theorem light_box_momentum (C U V γ : ℝ) (hC : 0 < C) :
    let Ep := U / 2 * (γ * (1 + V / C))
    let Em := U / 2 * (γ * (1 - V / C))
    Ep + Em = γ * U ∧ Ep / C - Em / C = γ * U * V / C ^ 2 := by
  intro Ep Em
  have hC0 : C ≠ 0 := hC.ne'
  constructor
  · simp only [Ep, Em]; ring
  · simp only [Ep, Em]; field_simp; ring

/-- LI-3, the headline. The added momentum of the box is `(U / C²) · γ V`: the momentum of a
rest energy `U` moving at `V`. So light held in a box adds `U / C²` to the box's resistance to a
push at low speed (`γ → 1`). -/
theorem light_box_inertia (C U V γ : ℝ) (hC : 0 < C) :
    U / 2 * (γ * (1 + V / C)) / C - U / 2 * (γ * (1 - V / C)) / C = (U / C ^ 2) * (γ * V) := by
  have hC0 : C ≠ 0 := hC.ne'
  field_simp
  ring

/-! ## Axioms -/

#print axioms photon_momentum
#print axioms light_box_momentum
#print axioms light_box_inertia

end Proofs.SR.LightInertia
