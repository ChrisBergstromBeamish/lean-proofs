import Claims.ParticleRequest

/-! Conditional conclusion. The physical marker and the trial axis stay
fixed in K. No equality to a relative update or to acceleration is assumed. -/
open MeasureTheory FrameDomain Set
namespace Probe

def exteriorRequest : Prop :=
  ∀ (τ : ℝ) (D : Region) (S : Set (Joint (Fin 2) τ D))
    [MeasurableSpace (Allowed S)] (μ : Measure (Allowed S)) [IsProbabilityMeasure μ]
    (d ℓ b L : ℝ),
    0 < d → 0 < ℓ → 0 < b → b + d ≤ L →
    Measurable (sep (S := S)) →
    (∀ᵐ a ∂μ, 0 < sep a) → Integrable (fun a => (sep a)⁻¹) μ →
    (∀ᵐ a ∂μ, sep a ≤ b) →
    (∀ r ∈ Icc 0 L, ∀ q ∈ Icc (-1) 1, 0 ≤ odds (signal μ) d ℓ r q) →
    d * avg (fun q => q) = 0 ∧
    (∀ r ∈ Icc 0 L, avg (odds (signal μ) d ℓ r) = 1) ∧
    shift (signal μ) d ℓ 0 = 0 ∧
    ContinuousOn (shift (signal μ) d ℓ) (Icc 0 L) ∧
    ∀ r ∈ Icc (b+d) L,
      shift (signal μ) d ℓ r = ℓ*d^2/(3*r^2) ∧
      0 < shift (signal μ) d ℓ r ∧ shift (signal μ) d ℓ r ≤ d ∧
      |r - shift (signal μ) d ℓ r| < r

end Probe
