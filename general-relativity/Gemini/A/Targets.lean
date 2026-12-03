import Gemini.A.GRClosure
import Gemini.A.WorkIntegral
import Gemini.A.Relay
import Gemini.A.SameT

/-!
# Gemini · A · Targets — NOT CERTIFIED: documented goals of agent A's share

Each `def <Name>_goal : Prop` states a claim that is not proved in a certified module, with its
claim ID, source location, class and the exact missing step. Nothing here is used by a certified
module; no certified result is conditional on a goal stated here unless its docstring says so by
name. Three kinds:

* **refuted as printed** (`_as_printed_goal`): the printed relation of a predicted failure, whose
  negation is certified (`_as_printed_fails`);
* **C-ML** (contract E.5): mathematics that mathlib lacks; the goal is the contract's signature;
* **open in this run**: class A/B claims whose proof was not completed here, with the exact
  remaining mathematical step (prompt 2, item 7). No new physical rule is proposed for any of them.
-/

open Real Filter Topology MeasureTheory Set

namespace GUT.Targets
open Coord WaveCore

/-! ### D.1 helper -/

/-- Helper of D.1 (mathematics): the Laplacian of a radial function. Missing step: the chain rule
for y ↦ φ(‖y‖) twice on E3 ∖ {0} (∂_i‖y‖ = y_i/‖y‖) and the trace. Not used by any certified
theorem (the certified W6-3-4 uses `radialLap` directly). -/
def lap3_radial_goal : Prop := ∀ (φ : ℝ → ℝ), ContDiffOn ℝ 2 φ (Ioi 0) → ∀ (x : E3), x ≠ 0 →
  lap3 (fun y => φ ‖y‖) x = radialLap φ ‖x‖

/-! ### Refuted as printed (their negations are certified) -/

/-- CS-7-1 (CS L271), PF E-12: r'' = Lf/(2r²) as printed. Refuted by
`WorkIntegral.CS_7_1_rpp_as_printed_fails` at every r > L. -/
def CS_7_1_rpp_as_printed_goal : Prop := ∀ (L r : ℝ), 0 < L → L < r →
  WorkIntegral.fS L r * deriv (WorkIntegral.fS L) r = L * WorkIntegral.fS L r / (2 * r ^ 2)

/-- W6-3-4 (W6 L91–95), PF E-01, as printed: ∇²Φ_a = 4πGρ_m. Refuted by
`WaveCore.W6_3_4_as_printed_fails` (at r = σ). -/
def W6_3_4_as_printed_goal : Prop := ∀ (G m σ r : ℝ), 0 < σ → 0 < r →
  radialLap (PhiA G m σ) r = 4 * π * G * rhoM m σ r

/-- AC-5-2 (AC L203–213), PF E-06, R₂₂ as printed. Refuted by
`GRClosure.AC_5_2_R22_as_printed_fails`. -/
def AC_5_2_R22_as_printed_goal : Prop := ∀ (A B : ℝ → ℝ) (c : ℝ), 0 < c → ContDiff ℝ 2 A →
  ContDiff ℝ 2 B → ∀ x : X4, 0 < x 1 → 0 < x 2 ∧ x 2 < π →
  Ric (staticAB A B c) x 2 2 = Real.exp (-2 * B (x 1)) * (1 + x 1 * (deriv A (x 1) - deriv B (x 1))) - 1

/-- AC-7-1 (AC L277–293), PF E-07, R_ij as printed. Refuted by
`GRClosure.AC_7_1_Rij_as_printed_fails`. -/
def AC_7_1_Rij_as_printed_goal : Prop := ∀ (a : ℝ → ℝ) (k c : ℝ), 0 < c → ContDiff ℝ 2 a →
  ∀ x : X4, 0 < a (x 0) → k * x 1 ^ 2 < 1 → 0 < x 1 → 0 < x 2 ∧ x 2 < π →
  Ric (flrw a k c) x 1 1 = (a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2 + 2 * k * c ^ 2) / c ^ 2
    * flrw a k c x 1 1

/-! ### C-ML (contract E.5) -/

/-- CS-8-2 (CS L308–314; AD L69), C-ML (E-49): F = 1 − ΣL_a/|x − x_a| solves ∇²F = 4πΣL_aδ in the
sense of distributions and is the unique such F → 1 with no further singularities. Missing:
the fundamental solution of the Laplacian on ℝ³ and uniqueness of harmonic functions with decay. -/
def CS_8_2_goal : Prop := ∀ {n : ℕ} (La : Fin n → ℝ) (xa : Fin n → E3),
  (∀ φ : E3 → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    ∫ y, (1 - ∑ a, La a / ‖y - xa a‖) * lap3 φ y = 4 * π * ∑ a, La a * φ (xa a)) ∧
  ∀ F : E3 → ℝ, ContinuousOn F {y | ∀ a, y ≠ xa a} → Tendsto F (cocompact E3) (𝓝 1) →
    (∀ φ : E3 → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
      ∫ y, F y * lap3 φ y = 4 * π * ∑ a, La a * φ (xa a)) →
    ∀ y, (∀ a, y ≠ xa a) → F y = 1 - ∑ a, La a / ‖y - xa a‖

/-- CS-8-6 (CS L345), C-ML (E-49): the shell theorem ("flux" wording UNTRACED). -/
def CS_8_6_goal : Prop := ∀ (ρ : ℝ → ℝ) (R : ℝ), 0 < R → Continuous ρ → (∀ s, R < s → ρ s = 0) →
  ∀ x : E3, R < ‖x‖ → ∫ y : E3, ρ ‖y‖ / ‖x - y‖ = (∫ y : E3, ρ ‖y‖) / ‖x‖

/-- W6-3-5 (W6 L91), C-ML (E-49): uniqueness of the decaying harmonic function on ℝ³. -/
def W6_3_5_goal : Prop := ∀ u : E3 → ℝ, ContDiff ℝ 2 u → (∀ x, lap3 u x = 0) →
  Tendsto u (cocompact E3) (𝓝 0) → u = 0

/-- W6-3-8 (W6 L107–109), C-ML (E-49), PF E-02, computed form: for the stated ψ the pair energy is
−(Gm²/d)erf(d/(√2σ)). Missing: the potential of a Gaussian density in ℝ³ in closed form. -/
def W6_3_8_computed_goal : Prop := ∀ (G m σ d : ℝ), 0 < σ → 0 < d → ∀ e₁ : E3, ‖e₁‖ = 1 →
  Ugrav G m m (fun x => psiG σ ‖x‖ ^ 2) (fun y => psiG σ ‖y‖ ^ 2) (d • e₁) = -(G * m ^ 2 / d) * erf (d / (Real.sqrt 2 * σ))

/-- W6-3-8, as printed (PF E-02): F_d is −∂U/∂d for the stated ψ. By `W6_3_9` (certified) the
printed F_d is −∂_d of −(Gm²/d)erf(d/(2σ)); with the computed U above it differs. -/
def W6_3_8_as_printed_goal : Prop := ∀ (G m σ d : ℝ), 0 < σ → 0 < d → ∀ e₁ : E3, ‖e₁‖ = 1 →
  -deriv (fun d => Ugrav G m m (fun x => psiG σ ‖x‖ ^ 2) (fun y => psiG σ ‖y‖ ^ 2) (d • e₁)) d = Fd G m σ d

/-! ### Open in this run (classes A and B), with the exact remaining step -/

/-- CS-8-1 (CS L302–311; AD L61–63), class B: F := 1 − ΣL_a/|x − x_a| is harmonic off the sources
and → 1 at infinity. Remaining step: ∇²(1/|y − a|) = 0 for y ≠ a on E3 via `lap3` (second
Fréchet derivatives of the norm in the basis `EuclideanSpace.single`), and the limit. -/
def CS_8_1_goal : Prop := ∀ {n : ℕ} (La : Fin n → ℝ) (xa : Fin n → E3),
  (∀ x, (∀ a, x ≠ xa a) → lap3 (fun y => 1 - ∑ a, La a / ‖y - xa a‖) x = 0) ∧
  Tendsto (fun y => 1 - ∑ a, La a / ‖y - xa a‖) (cocompact E3) (𝓝 1)

/-- CS-9.2-2 (CS L419–431), class B: N'' = C N on [0, ℓ₁] with the data ⟺ the integral form.
Difference found: the contract's signature is false for ℓ₁ ≤ 0 (for ℓ₁ < 0 the right side is
vacuous while the left asks N(0) = N_A), so the goal carries `0 < ℓ₁`. Remaining step: Taylor's
formula with integral remainder (integration by parts) and its converse by differentiating the
integral form twice on (0, ℓ₁) with continuity at the ends. -/
def CS_9_2_2_goal : Prop := ∀ (C N : ℝ → ℝ) (NA dNA ℓ₁ : ℝ), 0 < ℓ₁ → Continuous C → ContDiff ℝ 2 N →
  (((∀ l ∈ Icc 0 ℓ₁, deriv (deriv N) l = C l * N l) ∧ N 0 = NA ∧ deriv N 0 = dNA) ↔
    (∀ l ∈ Icc 0 ℓ₁, N l = NA + l * dNA + ∫ u in (0 : ℝ)..l, (l - u) * C u * N u))

/-- CS-9.2-3 (CS L434), class B: the curvature system with C_t = −L/r³, C_s = −L/(2r³), L = 1000,
data at r_A = 2000, gives r(9000) ≈ 9990.81, N(9000) ≈ 0.948635 and N = √(1 − L/r). Remaining step:
uniqueness for the nonlinear system on [0, 9000] (Lipschitz while r stays away from 0), the
identification of the solution with r(ℓ) given by ℓ = ∫_{2000}^{r} ds/√(1 − 1000/s), and rigorous
bounds on that integral's inverse at ℓ = 9000. -/
def CS_9_2_3_goal : Prop := ∀ (N r : ℝ → ℝ), ContDiff ℝ 2 N → ContDiff ℝ 2 r →
  (∀ l ∈ Icc (0 : ℝ) 9000, deriv (deriv N) l = -(1000 / r l ^ 3) * N l) →
  (∀ l ∈ Icc (0 : ℝ) 9000, deriv (deriv r) l = 1000 / (2 * r l ^ 3) * r l) →
  (N 0 = Real.sqrt (1 / 2) ∧ deriv N 0 = 1000 / (2 * 2000 ^ 2) ∧ r 0 = 2000 ∧ deriv r 0 = Real.sqrt (1 / 2)) →
  |r 9000 - 999081 / 100| < 1 / 100 ∧ |N 9000 - 948635 / 10 ^ 6| < 5 / 10 ^ 7 ∧
    N 9000 = Real.sqrt (1 - 1000 / r 9000)

/-- W6-6-7 (W6 L233; CS L978), class B after update 1 (U.10), conditional on the gravity paper's
interior law P-RP-INT (UNTRACED) in its differentiated form `hlaw`. Difference found in U.10's
signature: its first conjunct quantifies over every τ with r τ ≤ L, which fails for C² paths that
leave L and return with another energy (hlaw constrains only r < L); the derivation carries the
energy relation on the passage [0, τ_L], which is the goal here. Remaining step: existence of the
first time τ_L with r(τ_L) = L (r'' ≥ c²/(2L) while r < L), the energy integral on [0, τ_L], and
τ_L = ∫ ds/(c√(e² − (L/s − 1))) via the antiderivative
G(s) = √(s(ks − L))/(ck) + (L/(c k^{3/2})) log(√(ks) + √(ks − L)), k = e² + 1, with
`integrableOn_Ioo_deriv_of_nonneg` for the endpoint singularity at the base. -/
def W6_6_7_goal : Prop := ∀ (L e c : ℝ), 0 < L → 0 < e → 0 < c → ∀ r : ℝ → ℝ, ContDiff ℝ 2 r →
  r 0 = L / (1 + e ^ 2) → deriv r 0 = 0 →
  (∀ τ, r τ < L → deriv (deriv r) τ = c ^ 2 * L / (2 * r τ ^ 2)) →
  ∃ τL > 0, r τL = L ∧ (∀ τ ∈ Icc 0 τL, deriv r τ ^ 2 = c ^ 2 * (e ^ 2 - (L / r τ - 1))) ∧
    (∀ τ ∈ Ioo 0 τL, 0 < deriv r τ) ∧ deriv r τL = c * e ∧
    τL = ∫ s in (L / (1 + e ^ 2))..L, 1 / (c * Real.sqrt (e ^ 2 - (L / s - 1)))

/-- W6-6-11, the printed leads (photon article; U.10): e = 1/2, L = 1000, R = 1100. Remaining step:
rigorous quadrature (or a closed-form antiderivative in w = √(e² − F), a rational function of w,
with log and arctan bounds) of ∫ dr/(w(e + w)) at the three sending points. The limit itself is
certified (`Relay.W6_6_11`). -/
def W6_6_11_numbers_goal : Prop :=
  let lead := fun rs : ℝ => ∫ r in rs..(1100 : ℝ), 1 / (Real.sqrt ((1 / 2) ^ 2 - (1 - 1000 / r)) *
    (1 / 2 + Real.sqrt ((1 / 2) ^ 2 - (1 - 1000 / r))))
  |lead (1000 * (1 + 1 / 10 ^ 2)) - 215.5| < 0.05 ∧ |lead (1000 * (1 + 1 / 10 ^ 4)) - 235.6| < 0.05 ∧
    |lead (1000 * (1 + 1 / 10 ^ 6)) - 235.8| < 0.05

/-- W6-2-2 (W6 L60–67), class B (E-41: "≈" read as this limit). Remaining step: dominated
convergence for the double integral |R|·∫∫p₁p₂/|x − y + R| under the stated moment bounds. -/
def W6_2_2_goal : Prop := ∀ (G m₁ m₂ : ℝ) (p₁ p₂ : E3 → ℝ), (∀ x, 0 ≤ p₁ x) → (∀ x, 0 ≤ p₂ x) →
  Continuous p₁ → Continuous p₂ → ∫ x, p₁ x = 1 → ∫ x, p₂ x = 1 →
  Integrable (fun x => (1 + ‖x‖) * p₁ x) → Integrable (fun x => (1 + ‖x‖) * p₂ x) →
  (∃ C, ∀ x, p₁ x ≤ C) → (∃ C, ∀ x, p₂ x ≤ C) →
  Tendsto (fun R : E3 => ‖R‖ * Ugrav G m₁ m₂ p₁ p₂ R) (cocompact E3) (𝓝 (-G * m₁ * m₂))

/-- W6-2-3 (W6 L69–71), class B: F₁₂ = −∇_R U_grav. Remaining step: differentiation under the double
integral with the locally integrable kernel 1/|·|² on ℝ³ (dominated by compact support). -/
def W6_2_3_goal : Prop := ∀ (G m₁ m₂ : ℝ) (p₁ p₂ : E3 → ℝ), Continuous p₁ → Continuous p₂ →
  HasCompactSupport p₁ → HasCompactSupport p₂ → ∀ R : E3,
  HasGradientAt (Ugrav G m₁ m₂ p₁ p₂) ((G * m₁ * m₂) • ∫ x, ∫ y, (p₁ x * p₂ y / ‖x - y + R‖ ^ 3) • (x - y + R)) R

/-- W6-3-6 (W6 L99–101), class B: the erf series. Remaining step: termwise integration of the
exponential series of e^{−t²} on [0, x] (uniform convergence on compacts). -/
def W6_3_6_goal : Prop := ∀ x : ℝ,
  HasSum (fun n : ℕ => 2 / Real.sqrt π * ((-1) ^ n * x ^ (2 * n + 1) / (n.factorial * (2 * n + 1)))) (erf x)

/-- W6-3-10 (W6 L111–113), class B. Remaining step: the fifth-order Taylor bounds of erf and of
e^{−y²} near 0 (from W6-3-6 or from alternating-series remainders). -/
def W6_3_10_goal : Prop := ∀ (G m σ : ℝ), 0 < σ →
  (fun d => Fd G m σ d + G * m ^ 2 * d / (6 * Real.sqrt π * σ ^ 3)) =O[𝓝[>] 0] (fun d => d ^ 3)

/-- W6-3-11 (W6 L115), class B. Remaining step: 0 ≤ erf(y) − (2y/√π)e^{−y²} ≤ min(1, (4/(3√π))y³)
(erf ≤ 1 from `integral_gaussian_Ioi`), giving |F_d| ≤ min(Cd, C'/d²). -/
def W6_3_11_goal : Prop := ∀ (G m σ : ℝ), 0 < σ →
  Tendsto (Fd G m σ) (𝓝[>] 0) (𝓝 0) ∧ ∃ C, ∀ d > 0, |Fd G m σ d| ≤ C

/-- W6-3-12 (W6 L119), class B: x ↦ Φ_a(‖x‖) is C² on ℝ³. Remaining step: Φ_a(r) = −Gm(2/(√π a))
∫₀¹ e^{−r²t²/a²} dt (a = √2σ), and C^∞ of the parametric integral in x (mathlib has the first
derivative under the integral, `hasFDerivAt_integral_of_dominated_of_fderiv_le`; iterate twice). -/
def W6_3_12_goal : Prop := ∀ (G m σ : ℝ), 0 < σ → ContDiff ℝ 2 (fun x : E3 => PhiA0 G m σ ‖x‖)

/-- W6-3-13 (W6 L119–121), class B, PF E-03, computed form. Remaining step: as W6-3-12, then the
Hessian at 0 of ∫₀¹ e^{−‖x‖²t²/a²} dt is −(2/(3a²))δ_ij. -/
def W6_3_13_computed_goal : Prop := ∀ (G m σ : ℝ), 0 < σ → ∀ i j : Fin 3,
  -hess (fun x => PhiA0 G m σ ‖x‖) 0 i j = -(2 * G * m / (3 * Real.sqrt (2 * π) * σ ^ 3)) * (if i = j then 1 else 0)

/-- W6-3-14 (W6 L123), class B. Remaining step: as W6-3-12 with the bound of the second derivatives
of the parametric integral by C/a³ uniformly in x. -/
def W6_3_14_goal : Prop := ∃ C > 0, ∀ G m σ : ℝ, 0 < G → 0 < m → 0 < σ → ∀ (x : E3) (i j : Fin 3),
  |hess (fun x => PhiA0 G m σ ‖x‖) x i j| ≤ C * G * m / σ ^ 3

/-- W6-4-3, tt (W6 L153–164), class B, general relativity's (comparison; msg_815). Remaining step:
the coordinate Einstein tensor of diag(−Ac², B, r², r² sin²θ) with B = (1 − 2G𝓜_eff/(c²r))⁻¹, where
𝓜_eff is only C¹ (ρ_E continuous): `Curv.Riem_prod` needs second derivatives of every entry,
while G_tt uses only B'; a variant of the framework without B'' (the B'' terms cancel in G_tt and
G_rr) closes it. -/
def W6_4_3_tt_goal : Prop := ∀ (G c : ℝ), 0 < G → 0 < c → ∀ (S : GRClosure.StaticSource G c) (A : ℝ → ℝ),
  ContDiff ℝ 2 A → (∀ s, 0 < A s) → ∀ x : X4, 0 < x 1 → 0 < x 2 ∧ x 2 < π →
  Ein (GRClosure.staticAB' A (GRClosure.Bof G c S.ρE) c) x 0 0 =
    8 * π * G / c ^ 4 * (S.ρE (x 1) * A (x 1) * c ^ 2)

/-- W6-4-3, rr with zero radial stress (E-17), computed (PF E-04). Remaining step as for tt. -/
def W6_4_3_rr_computed_goal : Prop := ∀ (G c : ℝ), 0 < G → 0 < c → ∀ (S : GRClosure.StaticSource G c)
  (x : X4), 0 < x 1 → 0 < x 2 ∧ x 2 < π →
  Ein (GRClosure.staticAB' (GRClosure.Acorr G c S.ρE) (GRClosure.Bof G c S.ρE) c) x 1 1 = 0

/-- W6-4-3, rr as printed (PF E-04): with the printed sign. Expected refuted where 𝓜_eff(r) > 0. -/
def W6_4_3_rr_as_printed_goal : Prop := ∀ (G c : ℝ), 0 < G → 0 < c → ∀ (S : GRClosure.StaticSource G c)
  (x : X4), 0 < x 1 → 0 < x 2 ∧ x 2 < π →
  Ein (GRClosure.staticAB' (GRClosure.Aprinted G c S.ρE) (GRClosure.Bof G c S.ρE) c) x 1 1 = 0

open Matrix in
/-- AC-4-1 (AC L153–165), class A: the inverse ADM metric applied to n_μ gives n^μ, n·n = −1.
Remaining step: g·w = n_low for w = (1/N, −N^i/N) (a finite computation over `Fin.cases`), and
det g ≠ 0 from g·w = 0 ⟹ w = 0 (γ positive definite), then g⁻¹(g w) = w. -/
def AC_4_1_goal : Prop := ∀ (N : ℝ), 0 < N → ∀ (γ : Matrix (Fin 3) (Fin 3) ℝ), γ.PosDef → ∀ (Nsh : Fin 3 → ℝ),
  let Nlow := γ *ᵥ Nsh
  let g : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν =>
    Fin.cases (Fin.cases (-N ^ 2 + Nsh ⬝ᵥ Nlow) (fun j => Nlow j) ν)
      (fun i => Fin.cases (Nlow i) (fun j => γ i j) ν) μ
  g⁻¹ *ᵥ ![-N, 0, 0, 0] = ![1 / N, -Nsh 0 / N, -Nsh 1 / N, -Nsh 2 / N] ∧
    ![-N, 0, 0, 0] ⬝ᵥ (g⁻¹ *ᵥ ![-N, 0, 0, 0]) = -1

/-- AC-8-2 (AC L327–335), class B, conditional on AC-8-1's geodesic equation (C.5; `hgeo`), c = 1,
general relativity's (comparison). Difference found: the contract's signature does not assume X
differentiable (`hgeo` uses iterated `deriv`); the goal adds C². Remaining step: the Christoffel
symbols of `Coord.exterior` along X (from `Curv.Γ_gD`), the two first integrals by differentiating
(1 − r_s/r)t' and r²φ', and the u-equation from the normalization. -/
def AC_8_2_goal : Prop := ∀ (rs : ℝ), 0 < rs → ∀ X : ℝ → X4, (∀ α, ContDiff ℝ 2 (fun s => X s α)) →
  (∀ α τ, deriv (deriv (fun s => X s α)) τ +
    ∑ μ, ∑ ν, Γ (exterior rs 1) (X τ) α μ ν * deriv (fun s => X s μ) τ * deriv (fun s => X s ν) τ = 0) →
  (∀ τ, X τ 2 = π / 2) → (∀ τ, rs < X τ 1) →
  (∀ τ, ∑ μ, ∑ ν, exterior rs 1 (X τ) μ ν * deriv (fun s => X s μ) τ * deriv (fun s => X s ν) τ = -1) →
  ∃ E L : ℝ, (∀ τ, (1 - rs / X τ 1) * deriv (fun s => X s 0) τ = E) ∧
    (∀ τ, X τ 1 ^ 2 * deriv (fun s => X s 3) τ = L) ∧
    (L ≠ 0 → ∀ τ, (deriv (fun s => 1 / X s 1) τ / deriv (fun s => X s 3) τ) ^ 2 + (1 / X τ 1) ^ 2
      = (E ^ 2 - 1) / L ^ 2 + rs / L ^ 2 * (1 / X τ 1) + rs * (1 / X τ 1) ^ 3)

/-- W6-CX-1 (W6 L209; CS L958), class B, as the author's structural condition (msg_802). The
conjuncts on the energy and the momentum are certified (`SameT.AD_F1_4`; the energy conjunct is
the hypothesis P-L1-CE). Remaining step: the uniqueness of the FG1 geometry for a nonnegative source,
AF-7-2 (agent B's module `Coverage`, from AF (34)); with it the first conjunct follows at each T. -/
def W6_CX_1_goal : Prop := ∀ {n : ℕ} (κ : ℝ), 0 < κ → ∀ (e : ℝ → E3 → ℝ), (∀ T x, 0 ≤ e T x) →
  ∀ (Eenc : ℝ → ℝ), (∀ T, HasDerivAt Eenc 0 T) →
  ∀ (p Fo : Fin n → ℝ → E3), (∀ i T, HasDerivAt (p i) (Fo i T) T) → (∀ T, ∑ i, Fo i T = 0) →
  (∀ T (S₁ S₂ : FG1Geom.Solution κ (e T)), S₁.u = S₂.u) ∧ (∀ T, HasDerivAt Eenc 0 T) ∧
    (∀ T, HasDerivAt (fun T => ∑ i, p i T) 0 T)

/-! ### Without a signature (C-ML whose statement mathlib cannot express; C-MD)

* W6-1-6 (C-ML, E-50): the divergence theorem on bounded regions with piecewise-C¹ boundary.
* W6-3-15 (C-ML, E-53, with E-17, E-43); W6-5-2, W6-5-6 (C-ML, E-48); W6-CX-2 (C-ML, E-48);
  W6-CX-4 (C-ML, E-52; general relativity's retarded propagation, L3); W6-CX-5 (C-ML after update 1:
  general relativity's account; its model statement is W6-CX-7, certified as `GRClosure.W6_CX_5`);
  W6-11-3 (C-ML, E-48, E-53).
* AC-1-1, AC-1-2, AC-1-4, AC-1-6, AC-2-1, AC-3-1, AC-3-2, AC-4-2 (general identity), AC-4-3, AC-6-1,
  AC-6-2, AC-8-1, AC-8-5, AC-9-1, AC-11-2: C-ML (E-48, E-52, E-55), goals as stated in contract B.1.6.
* CS-9.5-2 (C-ML, E-49): the surface integral of ∇F over a closed surface around point sources
  equals 4πΣL_a; its "flux" wording is UNTRACED (the author's "No flux" words); no claim rests on it.
* W6-8-8 (C-MD, E-33): the momentum quantity of the cross-edge description is not defined in the
  package or in the gravity paper (the author's words on it are a HINT, not a definition).
-/

end GUT.Targets
