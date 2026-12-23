import Shared.FrameDomain

/-!
Requires: a fixed joint input, a positive clock, the local clock step in reference
units, integrable scaled work and the independently calibrated platform product.
Already proved: FrameDomain supplies the event and linked internal quotient.
Proves here: no implementation. This is the independent acceptance statement.
Exports: TransportRequest.request for every oriented segment of the common slice.
-/

namespace TransportRequest
open MeasureTheory FrameDomain

def request : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    [MeasurableSpace (Allowed S)] (A : Measure (Allowed S))
    (f m : Measure (Allowed S) → Slice τ D → ℝ) (x : ℝ → Slice τ D)
    (w : ℝ → ℝ) (C M a b : ℝ),
    (∀ s ∈ Set.uIcc a b, 0 < f A (x s)) →
    (∀ s ∈ Set.uIcc a b, HasDerivAt (fun t => f A (x t)) (w s / C ^ 2) s) →
    IntervalIntegrable (fun s => w s / (C ^ 2 * f A (x s))) volume a b →
    (∀ s ∈ Set.uIcc a b, f A (x s) * m A (x s) = M) →
    f A (x a) / f A (x b) =
      Real.exp (-(∫ s in a..b, w s / (C ^ 2 * f A (x s)))) ∧
    m A (x b) =
      Real.exp (-(∫ s in a..b, w s / (C ^ 2 * f A (x s)))) * m A (x a)

end TransportRequest
