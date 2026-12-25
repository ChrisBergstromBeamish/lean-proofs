import Claims.RadiusAudit
import Helpers.RadiusConversion
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# One test after every choice of units

## The simple idea

My original thought was, why are we trying to prove Navier–Stokes? Why don't we
just prove r?

What is the absolute value of r?

If I tell you that the radius of a sphere is 1, how big is the sphere? You can't
answer that question until I tell you what unit of measurement I'm using.

So, why don't we make the radius itself the unit of measurement?

Now, every radius is 1.

I can take a smaller radius R, make that my new unit of measurement, and repeat
the process indefinitely. I can make R arbitrarily small.

Let

a = r/R

and consider what happens as a → ∞.

We can apply the same logic to time, velocity, viscosity and every other quantity
that depends on our choice of units.

The interesting question is what remains after we've removed all these arbitrary
choices.

Can the dimensionless measurement get arbitrarily close to zero as we examine
smaller and smaller regions?

That's the entire idea. We've reduced our original radius test to a single
question that is independent of our choice of measurement units.

Lean establishes that these two questions are mathematically equivalent. Whether
every admissible flow satisfies the resulting condition remains open.

How we debugged it and how to run the verifier
https://github.com/ChrisBergstromBeamish/lean-proofs/blob/navier-stokes-radius-audit/proof-chains/Chains/NavierStokesRadius.md#how-we-debugged-it

**Requires** The fixed product integral in UnitsClaim.J, and a positive
ruler and clock for each physical radius. See NavierStokesRadius.md for the centered
16D input, the physical domain, numerator, denominator and Jacobian.

**Already proved** UnitsCore.units_and_search supplies unit covariance.
Mathlib supplies exists_pow_lt_of_lt_one.

**Proves here** G1–G10. A general equivalence with a single condition
that does not contain the cap or the two contraction constants. The
argument never assumes that measurements obey a fixed recurrence.

**Exports** AuditCore.full_reduction matches AuditClaim.request.
Both sides compare the same family of regions. The result proves no
particular flow has or lacks a positive lower bound.
-/

open MeasureTheory UnitsClaim

namespace AuditCore

theorem full_reduction :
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
    ¬ ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ s : ℝ, 0 < s → s ≤ a → ε ≤ j' s := by
  intro F _ μ _ V ν B h k L T hν hB hh hh1 hk hk1 hL hT j j'
  have same (s : ℝ) (hs : 0 < s) : j' s = j s :=
    (UnitsCore.units_and_search F μ V ν hν).1 (L s) (T s) s (hL s hs) (hT s hs)
  constructor
  · rintro drop ⟨a, ε, ha, hε, floorNew⟩
    let d := min a B
    have hd : 0 < d := lt_min ha hB
    have floorOld (s : ℝ) (hs : 0 < s) (hsd : s ≤ d) : ε ≤ j s := by
      rw [← same s hs]
      exact floorNew s hs (hsd.trans (min_le_left a B))
    have pos : 0 < j d := hε.trans_le (floorOld d hd le_rfl)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε pos) hk1
    have iter : ∀ m : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ d ∧ j r ≤ k ^ m * j d := by
      intro m
      induction m with
      | zero =>
        refine ⟨d, hd, le_rfl, ?_⟩
        rw [pow_zero, one_mul]
      | succ m ih =>
        obtain ⟨r, hr, hrd, bound⟩ := ih
        have positive := hε.trans_le (floorOld r hr hrd)
        obtain ⟨s, hs, hsr, less⟩ :=
          drop r hr (hrd.trans (min_le_right a B)) positive
        have hsd := (hsr.trans (mul_lt_of_lt_one_left hr hh1).le).trans hrd
        refine ⟨s, hs, hsd, ?_⟩
        rw [pow_succ', mul_assoc]
        exact less.trans (mul_le_mul_of_nonneg_left bound hk.le)
    obtain ⟨r, hr, hrd, bound⟩ := iter n
    exact (not_lt_of_ge ((floorOld r hr hrd).trans bound)) ((lt_div_iff₀ pos).1 hn)
  · intro noFloor r hr _ positive
    by_contra failed
    apply noFloor
    refine ⟨h * r, k * j r, mul_pos hh hr, mul_pos hk positive, ?_⟩
    intro s hs hsr
    rw [same s hs]
    exact le_of_not_gt (fun small => failed ⟨s, hs, hsr, small.le⟩)

end AuditCore

#print axioms AuditCore.full_reduction
