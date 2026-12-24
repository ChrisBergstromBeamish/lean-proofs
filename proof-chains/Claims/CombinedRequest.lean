import Shared.FrameDomain

/-!
Requires: one fixed admitted joint action and a path on the same bounded slice.
The caller supplies the local clock step, calibrated readings, and a physical
volume rule with the projection conditions at Q's actual local reading.
Already proved: FrameDomain gives the event and linked internal space.
Proves here: no implementation. This is the independent composition claim.
Exports: CombinedRequest.request with an extended nonnegative overlap.
-/

open FrameDomain MeasureTheory
open scoped ENNReal

namespace CombinedRequest

def request : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    [MeasurableSpace (Allowed S)] (A : Measure (Allowed S)) [IsProbabilityMeasure A]
    (f m : Measure (Allowed S) → Slice τ D → ℝ) (x : ℝ → Slice τ D)
    (w : ℝ → ℝ) (C M a b : ℝ)
    (V : ℝ → Measure (Slice τ D)) [SigmaFinite (V (m A (x b)))] (i j : ι),
    (∀ s ∈ Set.uIcc a b, 0 < f A (x s)) →
    (∀ s ∈ Set.uIcc a b, HasDerivAt (fun t => f A (x t)) (w s / C ^ 2) s) →
    IntervalIntegrable (fun s => w s / (C ^ 2 * f A (x s))) volume a b →
    (∀ s ∈ Set.uIcc a b, f A (x s) * m A (x s) = M) →
    Measurable (place (S := S) i) →
    Measurable (place (S := S) j) →
    A.map (place (S := S) i) ≪ V (m A (x b)) →
    A.map (place (S := S) j) ≪ V (m A (x b)) →
    let Γ := Real.exp (-(∫ s in a..b, w s / (C ^ 2 * f A (x s))))
    let Vt := V (Γ * m A (x a))
    let Vq := V (m A (x b))
    let p₁ := (A.map (place (S := S) i)).rnDeriv Vt
    let p₂ := (A.map (place (S := S) j)).rnDeriv Vt
    let q₂ := (A.map (place (S := S) j)).rnDeriv Vq
    f A (x a) / f A (x b) = Γ ∧
    m A (x b) = Γ * m A (x a) ∧
    Vt = Vq ∧
    (∫⁻ y, p₁ y ∂Vt) = 1 ∧
    (∫⁻ y, p₂ y ∂Vt) = 1 ∧
    (∫⁻ y, p₁ y * p₂ y ∂Vt) = ∫⁻ ω, q₂ (place (S := S) i ω) ∂A

end CombinedRequest
