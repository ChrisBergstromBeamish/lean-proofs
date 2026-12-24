import Shared.FrameDomain

/-!
Our Geometry · independent statements OG.1–5.
Observer K supplies D inside the causal boundary and the admitted set S.
A slice fixes the time coordinate, not an extra three-dimensional theory.
All comparisons use complete configurations. A route includes intermediate
time labels. No distribution, calibration or return law is inferred here.
-/
noncomputable section
open FrameDomain
namespace Foundations

/-- Local slots of a traceless skew-Hermitian generator. One imaginary
diagonal slot is dependent. Each strictly upper entry has two real slots. -/
abbrev SpecialSlots (n : ℕ) :=
  Fin (n - 1) ⊕ (Fin (n * (n - 1) / 2) × Fin 2)

abbrev InternalSlots := Fin 1 ⊕ SpecialSlots 2 ⊕ SpecialSlots 3
abbrev AllSlots := (Fin 3 ⊕ Fin 1) ⊕ InternalSlots

/-- A local parameter count, conditional on the chart of the linked quotient. -/
def dimensionRequest : Prop :=
  Fintype.card (SpecialSlots 2) = 3 ∧ Fintype.card (SpecialSlots 3) = 8 ∧
  Fintype.card InternalSlots = 12 ∧ Fintype.card AllSlots = 16

/-- Two real mode coefficients and rates on the quotient.
The mode projection is supplied, and need not be a new coordinate. -/
structure Mode where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def quarter (r : Mode) : Mode := ⟨-r.y, r.x, -r.v, r.u⟩
def reflectMode (r : Mode) : Mode := ⟨r.x, -r.y, r.u, -r.v⟩
def energy (M ω : ℝ) (r : Mode) : ℝ :=
  M / 2 * (r.u^2 + r.v^2 + ω^2 * (r.x^2 + r.y^2))
def turn (M : ℝ) (r : Mode) : ℝ := M * (r.x * r.v - r.y * r.u)

/-- Algebra for the fixed free-mode law and a common charge coefficient k (κ in the article).
This does not identify which model operation describes an antiparticle. -/
def conjugateRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    (project : Allowed S → Mode) (s : Allowed S) (M ω k : ℝ),
    let r := project s
    reflectMode (reflectMode r) = r ∧
    energy M ω (reflectMode r) = energy M ω r ∧
    turn M (reflectMode r) = -turn M r ∧
    k * turn M (reflectMode r) = -(k * turn M r) ∧
    turn M (quarter r) = turn M r ∧ energy M ω (quarter r) = energy M ω r

/-- E, linear momentum, total angular momentum, electric and baryon thirds.
Changing particle count is allowed. Sum every entry including apparatus once. -/
abbrev Totals := ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℤ × ℤ

/-- Enforce all balances at each matched time, even for zero-weight candidates.
Outgoing transfer is positive. Other entries and transfers must be known
independently to infer the missing entry. -/
def balanceRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    (before : Totals) (known missing outgoing : Allowed S → Totals),
    (∀ s, known s + missing s + outgoing s = before) →
    (∀ s, missing s = before - outgoing s - known s) ∧
    (∀ s t, outgoing s = outgoing t →
        known s + missing s = known t + missing t) ∧
    (∀ s, outgoing s = 0 → known s + missing s = before)

/-- Conversion of the whole amount only. f and γ refer to one actual
platform. Identification with the conserved gravitational amount is A3.3. -/
def readingRequest : Prop :=
  ∀ f γ m amount : ℝ, 0 < f → 0 < γ →
    (f * m / γ = amount ↔ m = γ * amount / f)

/-- At one step, assume the changes of momentum are the supplied impulses.
This gives no torque law and does not assert that an interaction is instantaneous. -/
def impulseRequest : Prop :=
  ∀ (ι : Type) (entries : Finset ι) (p impulse : ι → Fin 3 → ℝ),
    (∑ i ∈ entries, impulse i) = 0 →
    (∑ i ∈ entries, (p i + impulse i)) = ∑ i ∈ entries, p i

/-- Finite histories of complete configurations, with an instant at each step.
The caller restricts the histories to the permitted route set for one endpoint. -/
abbrev History (ι : Type) (D : Region) (n : ℕ) :=
  Fin (n + 1) → Σ τ : ℝ, Joint ι τ D

def power (a : ℂ) : ℝ := a.re^2 + a.im^2

/-- The two sets partition the routes to the same unrecorded alternative.
The physical cell weight multiplies the squared amplitude once. -/
def pathsRequest : Prop := by
  classical
  exact ∀ (ι : Type) (D : Region) (n : ℕ) (A : History ι D n → ℂ)
    (left right : Finset (History ι D n)) (weight : ℝ), Disjoint left right →
    let a := ∑ h ∈ left, A h
    let b := ∑ h ∈ right, A h
    weight * power (∑ h ∈ left ∪ right, A h) =
      weight * (power a + power b + 2 * (a.re * b.re + a.im * b.im))

/-- One scalar harmonic on the charge circle, with spin and color constant.
The two linked scalar return tests reduce to divisibility by three.
n is the unsigned harmonic. C and L are the wave speed and circumference. -/
def harmonicRequest : Prop :=
  (∀ n : ℕ, 0 < n → 3 ∣ n → 3 ≤ n) ∧ (3 ∣ (3 : ℕ)) ∧
  (∀ C L : ℝ, 0 < L → C / (L / 3) = 3 * C / L)

/-- C007 at phase 1. In one equal-action pair, a complete return swaps
the directions. This rule is an input. It is not implied by compactness. -/
def swap (p : ℂ × ℂ) : ℂ × ℂ := (p.2, p.1)
def paired (p : ℂ × ℂ) : ℂ × ℂ :=
  ((p.1 + (swap p).1) / 2, (p.2 + (swap p).2) / 2)

/-- Before and after one return, averaged with equal weights.
The test concerns this pair only. -/
def survivalRequest : Prop :=
  ∀ p : ℂ × ℂ,
    swap (paired p) = paired p ∧
    (swap p = p ↔ p.1 = p.2) ∧
    (paired p = 0 ↔ p.1 + p.2 = 0) ∧
    paired (paired p) = paired p

/-- A real, common-phase readout of opposite directions on this circle.
Here t is the phase ω times elapsed time. At n = 3 every zero of cos(3θ) is fixed for all times. -/
def wave (A θ t : ℝ) : ℝ :=
  A * Real.cos (3 * θ - t) + A * Real.cos (3 * θ + t)

def nodesRequest : Prop :=
  (∀ A θ t : ℝ, wave A θ t = 2 * A * Real.cos (3 * θ) * Real.cos t) ∧
  (∀ A t : ℝ, wave A (Real.pi / 6) t = 0) ∧
  (∀ A : ℝ, A ≠ 0 → wave A 0 0 ≠ 0)

/-- One-way input fails swap symmetry. Odd cancels and even survives. -/
def exchangeRequest : Prop :=
  swap ((1 : ℂ), 0) ≠ (1, 0) ∧
  paired ((1 : ℂ), -1) = 0 ∧ paired ((1 : ℂ), 1) = (1, 1)

/-- ROOT.COLLAPSE.REVERSAL (A5), supplied by the model. In this two-mode
case the candidate has already passed the other joint tests, including
conservation, compatibility and granularity. The vectors record directions
in K on the directions being tested (one axis through all 16),
separately from the internal amplitudes. A possible complete choice
need not be the configuration actually drawn. -/
def CollapseReversal {Ω : Type} {n : ℕ} (incoming : Fin n → ℝ)
    (direction : Ω → Fin n → ℝ) (weight : Ω → ℝ)
    (pattern : Ω → ℂ × ℂ) (canSelect : Ω → Prop) : Prop :=
  ∀ s, incoming ≠ 0 → direction s = -incoming → 0 < weight s →
    swap (pattern s) = pattern s → pattern s ≠ 0 → canSelect s

/-- Apply the collapse premise to a proposed reversed configuration.
The swap in paired is an internal return rule. It does not turn a
spatial direction vector around. The caller supplies a candidate with
that direction and a positive weight for the complete configuration. -/
def reversalRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    (n : ℕ) (incoming : Fin n → ℝ) (direction : Allowed S → Fin n → ℝ)
    (weight : Allowed S → ℝ) (visits : Allowed S → ℂ × ℂ)
    (canSelect : Allowed S → Prop),
    CollapseReversal incoming direction weight (fun s => paired (visits s)) canSelect →
    ∀ s, incoming ≠ 0 → direction s = -incoming → 0 < weight s →
      (visits s).1 + (visits s).2 ≠ 0 →
      canSelect s ∧ direction s ≠ incoming

end Foundations
