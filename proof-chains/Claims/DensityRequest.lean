import Shared.FrameDomain

/-!
Requires ROOT.GEOMETRY, ROOT.GRANULARITY and ROOT.COLLAPSE for a physical
preparation on the permitted joint slice S of observer K. Use the free static
T03 form with its rest constant, positive clock and speeds, and unit kinetic
normalization.
Already proved in FrameDomain from P1 N9a/b are the two return memberships.
Proves here nothing. The question concerns supplied derivatives at the tagged
slot after summing coherent contributions. It makes no frequency assumption.
Exports RegionalWave.restConstant, RegionalWave.density and
RegionalWave.densityRequest.
-/

open FrameDomain
namespace RegionalWave

/-- The rest constant k₀² of the free wave law, from the radii of the spin and
colour spaces. Rests on D1 (The rest constant) and T03 §6.1. -/
noncomputable def restConstant (Rs Rc : ℝ) : ℝ := 1 / (4 * Rs ^ 2) + 1 / Rc ^ 2

/-- Rests on T03 §6.1 and DERIVE-FORM-POSITIVE, in K units per dV_h dν.
The kinetic norm has measure dV_h dν / f. Spatial components use physical
orthonormal rulers. Each internal component includes v / R_a, ordered as
charge, spin and colour. The last term is v²k₀² times the squared value of the
wave. The rate is taken before restriction to time τ. -/
noncomputable def density {ι : Type} {τ : ℝ} {D : Region} {S : Set (Joint ι τ D)}
    (i : ι) (C v Rs Rc : ℝ) (f : Slice τ D → ℝ) (value rate : Allowed S → ℂ)
    (space : Allowed S → Fin 3 → ℂ) (inner : Allowed S → Fin 12 → ℂ)
    (w : Allowed S) : ℝ :=
  (‖rate w‖ ^ 2 / f (place i w) +
    f (place i w) * (C ^ 2 * (∑ j, ‖space w j‖ ^ 2) + ∑ a, ‖inner w a‖ ^ 2 +
      v ^ 2 * restConstant Rs Rc * ‖value w‖ ^ 2)) / 2

/-- Rests on the internally uniform lift, whose scaled derivatives vanish
on every fibre direction. C090 separately requires empty matter data. -/
def densityRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    (i : ι) (C v Rs Rc : ℝ) (f : Slice τ D → ℝ) (value rate : Allowed S → ℂ)
    (space : Allowed S → Fin 3 → ℂ) (inner : Allowed S → Fin 12 → ℂ)
    (w : Allowed S),
    0 < C → 0 < v → 0 < Rs → 0 < Rc → 0 < f (place i w) → (∀ a, inner w a = 0) →
    let e := density i C v Rs Rc f value rate space inner w
    0 ≤ e ∧ (0 < e ↔ rate w ≠ 0 ∨ (∃ j, space w j ≠ 0) ∨ value w ≠ 0)

end RegionalWave
