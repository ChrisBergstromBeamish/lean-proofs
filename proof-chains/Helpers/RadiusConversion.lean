import Claims.RadiusUnits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Changing the ruler and clock

My original thought was, why are we trying to prove Navier–Stokes?
Why don't we just prove r?

So, why don't we make the radius itself the unit of measurement?

The simple idea and how we debugged it
https://github.com/ChrisBergstromBeamish/lean-proofs/blob/navier-stokes-radius-audit/proof-chains/Chains/NavierStokesRadius.md#the-simple-idea

**Requires** UnitsClaim.J and UnitsClaim.change, Chains/NavierStokesRadius.md.
Same observer K, centered coordinates, time, three external directions and
the normalized linked internal space. Only positive choices of units.

**Already proved** Mathlib supplies the product integral, integral_congr_ae
and ordered field identities. The Jacobian is derived in the note.

**Proves here** One general theorem checking all unit changes and the
entire radius search in both directions. No decay premise. See the
G1–G10 review in Chains/NavierStokesRadius.md.

**Exports** UnitsCore.units_and_search matches UnitsClaim.request.
J is dimensionless. The application uses h = 1/2 and k = 1/8 and the
physical integrability and domain conditions of the note.
-/

open MeasureTheory UnitsClaim
namespace UnitsCore

theorem units_and_search :
  ∀ (F : Type) [MeasurableSpace F] (μ : Measure F) [IsProbabilityMeasure μ]
    (V : ℝ → (Fin 3 → ℝ) → F → Fin 3 → ℝ) (ν : ℝ), 0 < ν →
    (∀ L T s : ℝ, 0 < L → 0 < T →
      J μ (T * ν / L ^ 2) (UnitsClaim.change L T V) (s / L) = J μ ν V s) ∧
    (∀ r h k : ℝ, 0 < r →
      ((∃ R : ℝ, 0 < R ∧ R ≤ h * r ∧ J μ ν V R ≤ k * J μ ν V r) ↔
       (∃ q : ℝ, 0 < q ∧ q ≤ h ∧
         J μ 1 (UnitsClaim.change r (r ^ 2 / ν) V) q ≤
           k * J μ 1 (UnitsClaim.change r (r ^ 2 / ν) V) 1))) := by
  intro F _ μ _ V ν hν
  have convertJ : ∀ L T s : ℝ, 0 < L → 0 < T →
      J μ (T * ν / L ^ 2) (UnitsClaim.change L T V) (s / L) = J μ ν V s := by
    intro L T s hL hT
    unfold J
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    have clock : T * ((s / L) ^ 2 / (T * ν / L ^ 2) * z.1) = s ^ 2 / ν * z.1 := by
      field_simp
    have ruler : (fun j : Fin 3 => L * (s / L * z.2.1 j)) =
        (fun j => s * z.2.1 j) := by
      funext j
      field_simp
    have speed : ∀ v : ℝ, s / L / (T * ν / L ^ 2) * (T / L * v) = s / ν * v := by
      intro v
      field_simp
    simp only [UnitsClaim.change, clock, ruler, speed]
  refine ⟨convertJ, ?_⟩
  intro r h k hr
  have timePos : 0 < r ^ 2 / ν := div_pos (pow_pos hr 2) hν
  have visc : r ^ 2 / ν * ν / r ^ 2 = 1 := by field_simp
  have normalized : ∀ s : ℝ,
      J μ 1 (UnitsClaim.change r (r ^ 2 / ν) V) (s / r) = J μ ν V s := by
    intro s
    have eq := convertJ r (r ^ 2 / ν) s hr timePos
    rw [visc] at eq
    exact eq
  have outer := normalized r
  rw [div_self hr.ne'] at outer
  constructor
  · rintro ⟨R, hR, bound, small⟩
    refine ⟨R / r, div_pos hR hr, (div_le_iff₀ hr).2 bound, ?_⟩
    rw [normalized R, outer]
    exact small
  · rintro ⟨q, hq, bound, small⟩
    refine ⟨q * r, mul_pos hq hr, mul_le_mul_of_nonneg_right bound hr.le, ?_⟩
    have inner := normalized (q * r)
    rw [mul_div_cancel_right₀ q hr.ne'] at inner
    rw [inner, outer] at small
    exact small

end UnitsCore

#print axioms UnitsCore.units_and_search
