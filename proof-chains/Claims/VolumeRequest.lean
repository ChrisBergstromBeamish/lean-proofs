import Shared.FrameDomain

/-!
Requires the common bounded slice in K, the admitted joint configurations,
one normalized joint action and a common σ-finite physical volume.
Already proved in the geometry source are the linked returns used in FrameDomain.
This independent specification states no proof. It exports VolumeRequest.request.
The integral equality is in ℝ≥0∞. A finite value requires a separate bound.
-/

open FrameDomain MeasureTheory
open scoped ENNReal

namespace VolumeRequest

def request : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    [MeasurableSpace (Allowed S)] (A : Measure (Allowed S)) [IsProbabilityMeasure A]
    (V : Measure (Slice τ D)) [SigmaFinite V] (i j : ι),
    Measurable (place (S := S) i) →
    Measurable (place (S := S) j) →
    A.map (place (S := S) i) ≪ V →
    A.map (place (S := S) j) ≪ V →
    let p₁ := (A.map (place (S := S) i)).rnDeriv V
    let p₂ := (A.map (place (S := S) j)).rnDeriv V
    (∫⁻ x, p₁ x ∂V) = 1 ∧
    (∫⁻ x, p₂ x ∂V) = 1 ∧
    (∫⁻ x, p₁ x * p₂ x ∂V) = ∫⁻ ω, p₂ (place (S := S) i ω) ∂A

end VolumeRequest
