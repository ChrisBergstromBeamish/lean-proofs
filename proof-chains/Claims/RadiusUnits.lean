import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Unit changes for the cubic cylinder measurement

My original thought was, why are we trying to prove Navier–Stokes?
Why don't we just prove r?

So, why don't we make the radius itself the unit of measurement?

The simple idea and how we debugged it
https://github.com/ChrisBergstromBeamish/lean-proofs/blob/navier-stokes-radius-audit/proof-chains/Chains/NavierStokesRadius.md#the-simple-idea

**Requires** Chains/NavierStokesRadius.md. One observer K uses the static product
in project 13.2 §§2.1 and 6.4. The external coordinates are displacements
from the same event. The probability measure on F describes the linked
charge, spin and colour directions. V gives the three external components
at every time, position and internal argument.

**Already proved** The imports supply MeasureTheory.integral and
MeasureTheory.Measure.prod. The change from the moving cylinder to the
unit cylinder, including its Jacobian, is justified separately on paper.

**Proves here** Independent specification only. G1–G10 apply to the two
linked requirements of covariance and preservation of the full search.
No premise about the behaviour of V at smaller radii is assumed.

**Exports** UnitsClaim.J, UnitsClaim.change and UnitsClaim.request : Prop
(the last declaration is the closed proposition). The measurement is
dimensionless. Physical use takes positive radii, integrable cubic density
and nested cylinders inside the finite region. For the external readout
the lift is constant in the internal argument. Formal identities use
Lean's total integral, arbitrary real multipliers and arbitrary test fields.
-/

open MeasureTheory

namespace UnitsClaim

noncomputable def J {F : Type} [MeasurableSpace F] (μ : Measure F)
    (ν : ℝ) (V : ℝ → (Fin 3 → ℝ) → F → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∫ z in {z : ℝ × (Fin 3 → ℝ) × F |
      -1 < z.1 ∧ z.1 < 0 ∧ (∑ i : Fin 3, (z.2.1 i) ^ 2) < 1},
    (Real.sqrt (∑ i : Fin 3,
      (s / ν * V (s ^ 2 / ν * z.1) (fun j => s * z.2.1 j) z.2.2 i) ^ 2)) ^ 3
      ∂((volume : Measure ℝ).prod ((volume : Measure (Fin 3 → ℝ)).prod μ))

noncomputable def change {F : Type} (L T : ℝ)
    (V : ℝ → (Fin 3 → ℝ) → F → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (ξ : F) (i : Fin 3) : ℝ :=
  T / L * V (T * t) (fun j => L * x j) ξ i

def request : Prop :=
  ∀ (F : Type) [MeasurableSpace F] (μ : Measure F) [IsProbabilityMeasure μ]
    (V : ℝ → (Fin 3 → ℝ) → F → Fin 3 → ℝ) (ν : ℝ), 0 < ν →
    (∀ L T s : ℝ, 0 < L → 0 < T →
      J μ (T * ν / L ^ 2) (change L T V) (s / L) = J μ ν V s) ∧
    (∀ r h k : ℝ, 0 < r →
      ((∃ R : ℝ, 0 < R ∧ R ≤ h * r ∧ J μ ν V R ≤ k * J μ ν V r) ↔
       (∃ q : ℝ, 0 < q ∧ q ≤ h ∧
         J μ 1 (change r (r ^ 2 / ν) V) q ≤ k * J μ 1 (change r (r ^ 2 / ν) V) 1)))

end UnitsClaim
