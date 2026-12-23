import Shared.FrameDomain

/-!
Independent claim for the angular trial, gravity-16d-proof.html §§5,10,12.
The supplied law is on complete centred packet offsets in K. It includes
the admission tests and the physical measure. The spherical shell model
and the directional trial below are conditions on interpretation. They
are not predictions of the propagation of a particle beside a source.
-/
noncomputable section
open MeasureTheory FrameDomain Set
namespace Probe
variable {τ : ℝ} {D : Region} {S : Set (Joint (Fin 2) τ D)}

/-- Common K rulers on the projected offsets of the two prepared packets. -/
def sep (a : Allowed S) : ℝ :=
  Real.sqrt (∑ k : Fin 3, ((place 0 a).val.2 k - (place 1 a).val.2 k)^2)

variable [MeasurableSpace (Allowed S)]

/-- Eq. 29 shell average. Integrate all internal arguments of the given law. -/
def signal (μ : Measure (Allowed S)) (t : ℝ) : ℝ :=
  ∫ a, (max t (sep a))⁻¹ ∂μ

/-- Axial cosine of a uniform direction in the projected position sphere. -/
def avg (f : ℝ → ℝ) : ℝ := (∫ q in (-1 : ℝ)..1, f q) / 2

/-- Distance of a trial endpoint from the fixed marker (cosine rule). -/
def chord (d r q : ℝ) : ℝ := Real.sqrt (r^2 + d^2 - 2*r*d*q)

/-- Eq. 68 proposal relative to uniform directions. -/
def odds (V : ℝ → ℝ) (d ℓ r q : ℝ) : ℝ :=
  1 + ℓ * (V (chord d r q) - avg (fun u => V (chord d r u)))

/-- Axial component of the trial mean for particle 1, in metres. -/
def shift (V : ℝ → ℝ) (d ℓ r : ℝ) : ℝ :=
  d * avg (fun q => q * odds V d ℓ r q)

def angularRequest : Prop :=
  ∀ (τ : ℝ) (D : Region) (S : Set (Joint (Fin 2) τ D))
    [MeasurableSpace (Allowed S)] (μ : Measure (Allowed S)) (d ℓ L : ℝ),
    0 < d → Measurable (sep (S := S)) →
    (∀ᵐ a ∂μ, 0 < sep a) → Integrable (fun a => (sep a)⁻¹) μ →
    (∀ r ∈ Icc 0 L, ∀ q ∈ Icc (-1) 1, 0 ≤ odds (signal μ) d ℓ r q) →
    Continuous (signal μ) ∧
    d * avg (fun q => q) = 0 ∧
    shift (signal μ) d ℓ 0 = 0 ∧
    ContinuousOn (shift (signal μ) d ℓ) (Icc 0 L) ∧
    ∀ r ∈ Icc 0 L,
      avg (odds (signal μ) d ℓ r) = 1 ∧
      shift (signal μ) d ℓ r = d * (ℓ * avg (fun q => q * signal μ (chord d r q))) ∧
      shift (signal μ) d ℓ r ≤ d

end Probe
