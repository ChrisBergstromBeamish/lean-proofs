import Mathlib

/-!
# Gemini · Defs (contract D.1): shared definitions and premise structures

Agent A, prompt 2 (GEM-2A). Certified module: no `sorry`, no `axiom`, no trust-expanding step.

This file holds only definitions and documented structures; it states no claim.
* `erf`, `E3`, `lap3`, `radialLap`: mathematics (P-MATH-ERF, the coordinate Laplacian).
* `Coord`: the package's own coordinate formulas (P-MATH-COORD; AC L57, L67, L71; C2 L165).
* `L3.schwarzschild`: general relativity's comparison object (P-L3-SCHW), in its own namespace
  so that every use of it is visible. It is never a premise or a check of a package claim.
* `WorkIntegral.Exterior`: the held-frame data of CS §§3–6; every field is a premise of B.2,
  named after its ID, at the label the contract gives it.
* `FG1Geom.Solution`: AF (31)–(32), FG1's geometry variable.
* `WaveCore`: the definitions of W6 §§1–3 that agent B's modules also use (moved here from the
  contract's D.5 so that agent B needs only this file; the names are unchanged).
* `SameT.Config`, `SameT.dB` (contract D.4), used by the same-T premise of update U.10.

Differences from the contract's D.1 text (recorded in reports/GEM-2A_report.md):
* the helper lemma `lap3_radial` is not stated here (it carried a `sorry`); it is a documented
  goal in `Gemini.A.Targets`;
* `erf`: mathlib at the pinned commit has no error function (checked: no `erf` declaration under
  `Mathlib/`), so the definition below is the one used.
-/

open Real Filter Topology MeasureTheory Set

namespace GUT

/-- The standard error function (W6 L95; P-MATH-ERF): erf x = (2/√π)∫₀ˣ e^{−t²} dt.
mathlib at the pinned commit provides no error function. -/
noncomputable def erf (x : ℝ) : ℝ := 2 / Real.sqrt π * ∫ t in (0:ℝ)..x, Real.exp (-t ^ 2)

/-- ℝ³ with its Euclidean structure and Lebesgue measure (`d³x`). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate Laplacian on ℝ³ (mathematics, not a premise). -/
noncomputable def lap3 (u : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

/-- The radial form of the Laplacian for functions of r = ‖x‖: φ'' + (2/r)φ'. -/
noncomputable def radialLap (φ : ℝ → ℝ) (r : ℝ) : ℝ := deriv (deriv φ) r + 2 / r * deriv φ r

namespace Coord
/-! The package's own coordinate formulas (P-MATH-COORD): Γ from AC L57, the Riemann tensor
from AC L67 (= C2 L165), the Ricci contraction from AC L71. Index order of a chart:
(t, r, θ, φ) or (t, ℓ, θ, φ), as `Fin 4`. -/
abbrev X4 := Fin 4 → ℝ
variable (g : X4 → Matrix (Fin 4) (Fin 4) ℝ)

/-- ∂_μ f at x. -/
noncomputable def pd (f : X4 → ℝ) (μ : Fin 4) (x : X4) : ℝ := fderiv ℝ f x (Pi.single μ 1)
/-- g^{μν} as the matrix inverse. -/
noncomputable def ginv (x : X4) : Matrix (Fin 4) (Fin 4) ℝ := (g x)⁻¹
/-- Γ^a_{mn} = ½ g^{ab}(∂_m g_{bn} + ∂_n g_{mb} − ∂_b g_{mn}) (AC L57). -/
noncomputable def Γ (x : X4) (a m n : Fin 4) : ℝ :=
  (1 / 2) * ∑ b, ginv g x a b *
    (pd (fun y => g y b n) m x + pd (fun y => g y m b) n x - pd (fun y => g y m n) b x)
/-- R^ρ_{σμν} = ∂_μΓ^ρ_{νσ} − ∂_νΓ^ρ_{μσ} + Γ^ρ_{μλ}Γ^λ_{νσ} − Γ^ρ_{νλ}Γ^λ_{μσ} (AC L67). -/
noncomputable def Riem (x : X4) (ρ σ μ ν : Fin 4) : ℝ :=
  pd (fun y => Γ g y ρ ν σ) μ x - pd (fun y => Γ g y ρ μ σ) ν x +
    ∑ l, (Γ g x ρ μ l * Γ g x l ν σ - Γ g x ρ ν l * Γ g x l μ σ)
/-- R_{μν} = R^a_{μaν} (AC L71). -/
noncomputable def Ric (x : X4) (μ ν : Fin 4) : ℝ := ∑ a, Riem g x a μ a ν
/-- R = g^{μν}R_{μν}. -/
noncomputable def scal (x : X4) : ℝ := ∑ μ, ∑ ν, ginv g x μ ν * Ric g x μ ν
/-- G_{μν} = R_{μν} − ½ g_{μν} R. -/
noncomputable def Ein (x : X4) (μ ν : Fin 4) : ℝ := Ric g x μ ν - (1 / 2) * g x μ ν * scal g x
/-- R_{abcd} = g_{ae} R^e_{bcd}. -/
noncomputable def RiemLow (x : X4) (a b c d : Fin 4) : ℝ := ∑ e, g x a e * Riem g x e b c d
/-- Orthonormal components for a diagonal metric. -/
noncomputable def onb (x : X4) (a b c d : Fin 4) : ℝ :=
  RiemLow g x a b c d / Real.sqrt |g x a a * g x b b * g x c c * g x d d|
/-- R_{abcd}R^{abcd}. -/
noncomputable def kretschmann (x : X4) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ a', ∑ b', ∑ c', ∑ d',
    RiemLow g x a b c d * ginv g x a a' * ginv g x b b' * ginv g x c c' * ginv g x d d' *
      RiemLow g x a' b' c' d'

/-- AC §5.1: diag(−e^{2A}c², e^{2B}, r², r² sin²θ) in (t, r, θ, φ). -/
noncomputable def staticAB (A B : ℝ → ℝ) (c : ℝ) : X4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
  Matrix.diagonal ![-(Real.exp (2 * A (x 1))) * c ^ 2, Real.exp (2 * B (x 1)), x 1 ^ 2,
    x 1 ^ 2 * Real.sin (x 2) ^ 2]
/-- C2 §5, CS §9.2: diag(−N(ℓ)²c², 1, r(ℓ)², r(ℓ)² sin²θ) in (t, ℓ, θ, φ). -/
noncomputable def staticNl (N r : ℝ → ℝ) (c : ℝ) : X4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
  Matrix.diagonal ![-(N (x 1)) ^ 2 * c ^ 2, 1, r (x 1) ^ 2, r (x 1) ^ 2 * Real.sin (x 2) ^ 2]
/-- CS L220 and W6 L345: diag(−Fc², 1/F, r², r² sin²θ) with F = 1 − L/r, on r > L. -/
noncomputable def exterior (L c : ℝ) : X4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
  Matrix.diagonal ![-(1 - L / x 1) * c ^ 2, 1 / (1 - L / x 1), x 1 ^ 2,
    x 1 ^ 2 * Real.sin (x 2) ^ 2]
/-- AC §7.1: FLRW, diag(−c², a²/(1 − kr²), a²r², a²r² sin²θ). -/
noncomputable def flrw (a : ℝ → ℝ) (k c : ℝ) : X4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
  Matrix.diagonal ![-c ^ 2, a (x 0) ^ 2 / (1 - k * x 1 ^ 2), a (x 0) ^ 2 * x 1 ^ 2,
    a (x 0) ^ 2 * x 1 ^ 2 * Real.sin (x 2) ^ 2]
end Coord

namespace L3
/-- The Schwarzschild exterior: general relativity's comparison object (P-L3-SCHW, IMPORT,
class L3), kept in its own namespace so that its use is visible. Never a premise. -/
noncomputable def schwarzschild (G M c : ℝ) : Coord.X4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
  Matrix.diagonal ![-(1 - 2 * G * M / (c ^ 2 * x 1)) * c ^ 2, 1 / (1 - 2 * G * M / (c ^ 2 * x 1)),
    x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]
end L3

namespace WorkIntegral
/-- The held-frame data of CS §§3–6 on r > L, L = 2G𝓜/c². Every field is a premise of B.2.
`g` is the radial component of the gravitational acceleration along increasing r (negative when
it points inward); g_hold = −g. `m` is a free probe's local energy-equivalent reading
(P-CS-A1, IMPORT: m = γm₀); `ell` is the proper radial distance.
Labels (B.2): P-CS-M1, P-CS-M2, P-CS-M3, P-CS-M4 are UNTRACED (L2); M4's "flux" wording is
UNTRACED under the author's "No flux" words, and the field `hM4` is the pointwise form
f g_hold = G𝓜/r² that CS L196 also states. A frame held at rest is a way to calculate what a
frame at that place would read; no field requires a body at rest. -/
structure Exterior where
  G : ℝ
  c : ℝ
  M : ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  m : ℝ → ℝ
  ell : ℝ → ℝ
  hG : 0 < G
  hc : 0 < c
  hM : 0 < M
  hf : ∀ r, 2 * G * M / c ^ 2 < r → 0 < f r
  hm : ∀ r, 2 * G * M / c ^ 2 < r → 0 < m r
  /-- P-CS-M3: dℓ/dr = 1/f on the held branch. -/
  hM3 : ∀ r, 2 * G * M / c ^ 2 < r → HasDerivAt ell (1 / f r) r
  /-- P-CS-M1: d(mc²) = m g·dℓ, so dm/dr = m g (dℓ/dr)/c². -/
  hM1 : ∀ r, 2 * G * M / c ^ 2 < r → HasDerivAt m (m r * g r / c ^ 2 * (1 / f r)) r
  /-- P-CS-M2: the free probe's reference count f·m is the same at every radius. -/
  hM2 : ∀ r₁ r₂, 2 * G * M / c ^ 2 < r₁ → 2 * G * M / c ^ 2 < r₂ → f r₁ * m r₁ = f r₂ * m r₂
  /-- P-CS-M4 in the pointwise form CS L196 states: f·g_hold = G𝓜/r². -/
  hM4 : ∀ r, 2 * G * M / c ^ 2 < r → f r * (-(g r)) = G * M / r ^ 2
  /-- ∞-norm: f → 1. -/
  hnorm : Tendsto f atTop (𝓝 1)

/-- L = 2G𝓜/c². -/
noncomputable def Exterior.L (E : Exterior) : ℝ := 2 * E.G * E.M / E.c ^ 2
/-- F = f². -/
noncomputable def Exterior.F (E : Exterior) (r : ℝ) : ℝ := E.f r ^ 2
end WorkIntegral

namespace FG1Geom
/-- AF (31)–(32): FG1's geometry variable u for a nonnegative source e (P-AF-FG1, UNTRACED).
AF L308 names an "admitted decay/finite-energy class" without defining it; `hgrad` and `hdecay`
are the contract's sufficient reading of it (technical hypotheses, not physics), chosen so that
the boundary term of AF (34) vanishes, which is all AF uses. -/
structure Solution (κ : ℝ) (e : E3 → ℝ) where
  u : E3 → ℝ
  hu : ContDiff ℝ 2 u
  heq : ∀ x, lap3 u x = 2 * π * κ * e x * u x
  hinf : Tendsto u (cocompact E3) (𝓝 1)
  hgrad : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2)
  hdecay : Tendsto (fun x : E3 => ‖x‖ ^ 2 * ‖fderiv ℝ u x‖) (cocompact E3) (𝓝 0)
end FG1Geom

namespace WaveCore
/-! Definitions of W6 §§1–3 (contract D.5), placed here because agent B's modules
`BornExponent` and `OverlapCurved` use them (`open WaveCore`). -/

/-- ∂_k u at x for a complex-valued u on ℝ³. -/
noncomputable def dx (u : E3 → ℂ) (k : Fin 3) (x : E3) : ℂ :=
  fderiv ℝ u x (EuclideanSpace.single k 1)
/-- The coordinate Laplacian of a complex-valued u on ℝ³. -/
noncomputable def lapC (u : E3 → ℂ) (x : E3) : ℂ :=
  ∑ k, fderiv ℝ (fun y => dx u k y) x (EuclideanSpace.single k 1)
/-- P-W6-TDSE (IMPORT, quantum mechanics, L2 adopted) with a real potential (P-W6-REALV,
E-18: V takes real values; the type ℝ → E3 → ℝ carries the condition). -/
def TDSE (ħ m : ℝ) (V : ℝ → E3 → ℝ) (ψ : ℝ → E3 → ℂ) : Prop :=
  ∀ t x, Complex.I * ħ * deriv (fun s => ψ s x) t =
    -(ħ ^ 2 / (2 * m)) * lapC (ψ t) x + V t x * ψ t x

/-- U_grav for densities p₁, p₂ whose centres differ by R (W6 L57–58; P-W6-UGRAV, IMPORT). -/
noncomputable def Ugrav (G m₁ m₂ : ℝ) (p₁ p₂ : E3 → ℝ) (R : E3) : ℝ :=
  -G * m₁ * m₂ * ∫ x, ∫ y, p₁ x * p₂ y / ‖x - y + R‖

/-- W6 L85: the Gaussian packet (πσ²)^{−3/4} e^{−r²/(2σ²)} (P-W6-GAUSS). -/
noncomputable def psiG (σ r : ℝ) : ℝ := (π * σ ^ 2) ^ (-(3 : ℝ) / 4) * Real.exp (-r ^ 2 / (2 * σ ^ 2))
/-- W6 L89: ρ_m = m(πσ²)^{−3/2} e^{−r²/σ²}. -/
noncomputable def rhoM (m σ r : ℝ) : ℝ := m * (π * σ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-r ^ 2 / σ ^ 2)
/-- W6 L95: Φ_a(r) = −(Gm/r) erf(r/(√2σ)). -/
noncomputable def PhiA (G m σ r : ℝ) : ℝ := -(G * m / r) * erf (r / (Real.sqrt 2 * σ))
/-- Φ_a with its centre value −Gm√(2/π)/σ at r = 0 (W6 L105). -/
noncomputable def PhiA0 (G m σ r : ℝ) : ℝ :=
  if r = 0 then -G * m * Real.sqrt (2 / π) / σ else PhiA G m σ r
/-- W6 L109: the printed F_d. -/
noncomputable def Fd (G m σ d : ℝ) : ℝ :=
  -(G * m ^ 2 / d ^ 2) * (erf (d / (2 * σ)) - d / (σ * Real.sqrt π) * Real.exp (-d ^ 2 / (4 * σ ^ 2)))
/-- ∂_i∂_j u at x. -/
noncomputable def hess (u : E3 → ℝ) (x : E3) (i j : Fin 3) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)
end WaveCore

namespace SameT
/-- A configuration of n bodies in ℝ³ (contract D.4). -/
abbrev Config (n : ℕ) := Fin n → E3
/-- ∂B/∂x_i as a linear functional on E3 (contract D.4). -/
noncomputable def dB {n : ℕ} (B : Config n → ℝ) (x : Config n) (i : Fin n) : E3 →L[ℝ] ℝ :=
  (fderiv ℝ B x).comp (ContinuousLinearMap.single ℝ (fun _ => E3) i)
end SameT

end GUT
