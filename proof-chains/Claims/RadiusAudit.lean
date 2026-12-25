import Claims.RadiusUnits

/-!
# All starting radii under arbitrary choices of units

My original thought was, why are we trying to prove Navier–Stokes?
Why don't we just prove r?

So, why don't we make the radius itself the unit of measurement?

The simple idea and how we debugged it
https://github.com/ChrisBergstromBeamish/lean-proofs/blob/navier-stokes-radius-audit/proof-chains/Chains/NavierStokesRadius.md#the-simple-idea

**Requires** Chains/NavierStokesRadius.md and the static product comparison of
project 13.2 §§2.1 and 6.4. Fix observer K and the same event. The physical
measurement uses integrable cubic density on nested interior cylinders,
the constant-fibre lift and the normalized linked internal volume.
The sizes L(s) and T(s) are positive on positive radii. Each choice is
used for the entire measurement at that radius.

**Already proved** UnitsClaim.J and UnitsClaim.change specify the product
readout and coordinate conversion used in UnitsCore.units_and_search.
The original physical radius labels both sides of the comparison.

**Proves here** Independent specification under G1–G10. The implementing
theorem must equate success at every positive outer reading with absence
of a positive lower bound on an entire interval approaching zero. Neither
success nor vanishing is assumed.

**Exports** AuditClaim.request : Prop. All positive caps and both
contractions in (0,1) are quantified. The lower bound is on dimensionless
values, even when separate rulers and clocks are chosen at each radius.
Only radii up to the smaller of the cap and the proposed interval endpoint
are needed to test the contradiction.
-/

open MeasureTheory UnitsClaim

namespace AuditClaim

def request : Prop :=
  ∀ (F : Type) [MeasurableSpace F] (μ : Measure F) [IsProbabilityMeasure μ]
    (V : ℝ → (Fin 3 → ℝ) → F → Fin 3 → ℝ) (ν B h k : ℝ) (L T : ℝ → ℝ),
    0 < ν → 0 < B → 0 < h → h < 1 → 0 < k → k < 1 →
    (∀ s : ℝ, 0 < s → 0 < L s) →
    (∀ s : ℝ, 0 < s → 0 < T s) →
    let j := J μ ν V
    let j' := fun s : ℝ =>
      J μ (T s * ν / (L s) ^ 2) (UnitsClaim.change (L s) (T s) V) (s / L s)
    (∀ r : ℝ, 0 < r → r ≤ B → 0 < j r →
      ∃ s : ℝ, 0 < s ∧ s ≤ h * r ∧ j s ≤ k * j r) ↔
    ¬ ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ s : ℝ, 0 < s → s ≤ a → ε ≤ j' s

end AuditClaim
