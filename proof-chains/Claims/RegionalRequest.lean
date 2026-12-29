import Claims.DensityRequest
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Requires one K preparation on S as in densityRequest and a supplied joint
physical measure. Its normalized internal measure and curved spatial volume
occur once. The physical interpretation as a placed source additionally
requires PLACE and the stationary box relation in OBL-WM-S1/S2.
Already specified in RegionalWave.density is the full static T03 form.
Proves here nothing. Test a region of the tagged slot without factorization.
Exports RegionalWave.regionalRequest.
-/

open FrameDomain MeasureTheory
namespace RegionalWave

/-- Rests on A3 N11–12 for the amount E/C². B₀ and B₁ are the independent
signed sums of all other energies in the same region, in K joules. -/
def regionalRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    [MeasurableSpace (Allowed S)] (μ : Measure (Allowed S))
    (i : ι) (C v Rs Rc : ℝ) (f : Slice τ D → ℝ) (value rate : Allowed S → ℂ)
    (space : Allowed S → Fin 3 → ℂ) (inner : Allowed S → Fin 12 → ℂ)
    (R : Set (Slice τ D)) (B₀ B₁ : ℝ),
    let W := {w : Allowed S | place i w ∈ R}
    let e := density i C v Rs Rc f value rate space inner
    0 < C → 0 < v → 0 < Rs → 0 < Rc → (∀ w : Allowed S, 0 < f (place i w)) →
    (∀ w a, inner w a = 0) → MeasurableSet W → IntegrableOn e W μ →
    let E := ∫ w in W, e w ∂μ
    0 ≤ E / C ^ 2 ∧
    (0 < E / C ^ 2 ↔
      0 < μ ({w | rate w ≠ 0 ∨ (∃ j, space w j ≠ 0) ∨ value w ≠ 0} ∩ W)) ∧
    ((B₁ + E) / C ^ 2 = B₀ / C ^ 2 ↔ B₁ - B₀ = -E)

end RegionalWave
