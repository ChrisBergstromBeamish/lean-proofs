import Gemini.B.Reconstruction
import Gemini.B.BornExponent
import Gemini.B.OverlapCurved
import Gemini.B.JointMetric
import Gemini.B.Coverage

/-!
# Gemini · B · Targets (NOT certified): documented goals of agent B's modules

Agent B, prompt 2 (GEM-2B). Each `def <Name>_goal : Prop` states a claim of agent B's share that is
not certified in this run, at the strength the contract (D.6–D.10) gives it, with the claim ID,
the source location and the exact missing step. Nothing here is proved; nothing certified depends
on these definitions, except where a certified theorem takes one of them as an explicit, named
hypothesis (C.5 conditional certification): `Coverage.AF_7_3`, `Coverage.AF_8_5` take
`Coverage.AF_7_2_stmt`; `BornExponent.AA_2_10` takes AA-2-9's consequence as `hcons`.

Two kinds of entries:
* **not completed in this run** (class A or B): the mathematics is in mathlib's reach; the missing
  step is named; no physical premise is missing.
* **blocked** (class C-ML: mathlib lacks the mathematics, E-48 … E-55; class C-MD: the package lacks
  a definition, E-44, no `def` because the term is not defined and inventing it is forbidden).
-/

open Real Filter Topology MeasureTheory Set Matrix

namespace GUT.Targets
open Coord WaveCore

/-! ## Reconstruction (C2) -/

/-- C2-1-2 (C2 L27, L139), class B, not completed: zero Ricci scalar with nonzero Kretschmann
invariant for diag(−Fc², 1/F, r², r²sin²θ). Missing step: the second coordinate derivatives of the
Christoffel symbols of `Coord.exterior` (differentiability of x ↦ Γ(x) and the 4⁴ sum), a long but
finite symbolic computation (`curv_check.py` gives R = 0, K = 12L²/r⁶). -/
def C2_1_2_goal : Prop := ∀ (L c : ℝ) (x : X4), 0 < L → 0 < c → L < x 1 → (0 < x 2 ∧ x 2 < π) →
  scal (exterior L c) x = 0 ∧ kretschmann (exterior L c) x ≠ 0

/-- C2-R3-1 (C2 L187–201; L33, L76–80), class B, not completed. Missing steps: a normed-algebra
instance on `Matrix (Fin 4) (Fin 4) ℝ` (the contract's D.6 note), global existence and uniqueness for
the linear matrix ODE J'' = −KJ on [0, s₁] with continuous K (Picard iteration / Grönwall on a
compact interval), and the two-fold FTC for the integral form. Stated here in the entrywise form
that needs no instance: J is given by its 16 entries. -/
def C2_R3_1_goal : Prop := ∀ (K : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (JA dJA : Matrix (Fin 4) (Fin 4) ℝ)
  (s₁ : ℝ), (∀ i j, Continuous fun s => K s i j) → 0 < s₁ →
  ∃! J : ℝ → Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, ContDiffOn ℝ 2 (fun s => J s i j) (Icc 0 s₁)) ∧
    (∀ s ∈ Icc 0 s₁, ∀ i j, deriv (deriv fun s => J s i j) s = -(K s * J s) i j) ∧ J 0 = JA ∧
    (∀ i j, deriv (fun s => J s i j) 0 = dJA i j)

/-- C2-R4-3 (C2 L239), class B, not completed: 𝖩_x(1) = I − (1/6)𝖪_x(0) + O(|x|³). Missing step: the
Grönwall-type estimate on the Volterra equation of C2-R3-1 (needs C2_R3_1_goal and a matrix norm). -/
def C2_R4_3_goal : Prop := ∃ C > (0 : ℝ), ∀ (K : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (K0 : Matrix (Fin 4) (Fin 4) ℝ)
  (J : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (δ ε : ℝ), (∀ i j, Continuous fun s => K s i j) →
  (∀ i j, ContDiff ℝ 2 fun s => J s i j) →
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, deriv (deriv fun s => J s i j) s = -(K s * J s) i j) → J 0 = 0 →
  (∀ i j, deriv (fun s => J s i j) 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) →
  (∀ v ∈ Icc (0 : ℝ) 1, ∀ i j, |K v i j - K0 i j| ≤ δ) → (∀ i j, |K0 i j| ≤ ε) → ε ≤ 1 →
  ∀ i j, |J 1 i j - (1 - (1 / 6 : ℝ) • K0) i j| ≤ C * (δ + ε ^ 2)

-- C2-A02, C2-R2-1, C2-R2-2, C2-R4-1, C2-R4-2, C2-R4-4, C2-R6-1, C2-R7-3: class C-ML (E-48:
-- pseudo-Riemannian geometry beyond coordinate formulas — the Levi-Civita connection as a
-- connection, geodesics, parallel transport, the exponential map, Killing symmetry). The contract
-- gives these as comments without signature (D.6); C2-R4-2's pullback formula as a definition is
-- finite algebra. C2-R6-1 and C2-R7-3 also rest on P-C2-P06 (general relativity's, L3-USED).

/-! ## BornExponent (AA) -/

open BornExponent in
/-- AA-1-1 (AA L27–33), class C-ML (E-51, through AA-2-9): documented target (contract D.7). -/
def AA_1_1_goal : Prop := ∀ (κ : ℝ), 0 < κ → ∀ (F : ℝ → ℝ), Measurable F → (∀ A, 0 ≤ A → 0 ≤ F A) →
  (∀ (Ψ : FreeEvolution κ) t, Integrable (fun x => F ‖Ψ.ψ t x‖)) →
  (∀ (Ψ : FreeEvolution κ) t, 0 < ∫ x, F ‖Ψ.ψ t x‖) →
  (∀ (Ψ : FreeEvolution κ) t, ∫ x, F ‖Ψ.ψ t x‖ = ∫ x, F ‖Ψ.ψ 0 x‖) →
  ∃ V > 0, ∀ A, 0 ≤ A → F A = V * A ^ 2

open BornExponent in
/-- AA-1-2 (AA L35), class B, not completed. Missing steps: AA-2-4 … AA-2-7 below (the radial
integral of E3, the Abel inversion with Tonelli, the Lebesgue differentiation). -/
def AA_1_2_goal : Prop := ∀ (κ : ℝ), 0 < κ → ∀ (G : ℝ → ℝ), Measurable G → (∀ r, 0 ≤ G r) →
  (∀ s > 0, Integrable (fun x : E3 => G (nS s x))) →
  (∀ s₀ > 0, ∀ t ≥ 0, ∫ x, G (nS (sAt κ s₀ t) x) = ∫ x, G (nS s₀ x)) →
  (∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), G r = (∫ x, G (nS 1 x)) * r) ∧
    (ContinuousOn G (Ioi 0) → ∀ r > 0, G r = (∫ x, G (nS 1 x)) * r) ∧
    (ContinuousAt G 0 → G 0 = 0)

open BornExponent in
/-- AA-1-3 (AA L35), class C-ML (E-51): documented target (contract D.7). -/
def AA_1_3_goal : Prop := ∀ (κ : ℝ), 0 < κ → ∀ (G : ℝ → ℝ), Measurable G → (∀ r, 0 ≤ G r) →
  (∀ (Ψ : FreeEvolution κ) t, Integrable (fun x => G (Complex.normSq (Ψ.ψ t x)))) →
  (∀ Ψ : FreeEvolution κ, ((∃ s₀ > 0, ∀ t x, Complex.normSq (Ψ.ψ t x) = nS (sAt κ s₀ t) x) ∨
      (∃ r₀ R₁ R₂ p, Plateau r₀ R₁ R₂ p ∧ ∀ x, Complex.normSq (Ψ.ψ 0 x) = p ‖x‖)) →
    ∀ t, ∫ x, G (Complex.normSq (Ψ.ψ t x)) = ∫ x, G (Complex.normSq (Ψ.ψ 0 x))) →
  ∃ V, ∀ r ≥ 0, G r = V * r

open BornExponent in
/-- AA-2-1 (AA L47–51), class B, not completed. Missing step: the derivatives of the principal
complex powers (s₀²/b(t))^{3/2} and of the Gaussian in t and x (`lapC` of a function of ‖x‖²) and
the algebra of Re b > 0 (`appA_check.py` confirms the identity numerically). -/
def AA_2_1_goal : Prop := ∀ (κ s₀ : ℝ), 0 < κ → 0 < s₀ →
  (∀ t x, Complex.I * deriv (fun s => psiE2 κ s₀ s x) t = -(κ / 2) * lapC (psiE2 κ s₀ t) x) ∧
    ∀ t x, Complex.normSq (psiE2 κ s₀ t x) = nS (sAt κ s₀ t) x

/-- AA-2-4 (AA L59–61), class B, not completed. Missing step: polar coordinates on ℝ³ for a radial
lintegral, then u = |x|²/s² (mathlib has the polar coordinates of ℝ², not a ready radial formula on
EuclideanSpace ℝ (Fin 3)). -/
def AA_2_4_goal : Prop := ∀ (G : ℝ → ℝ), Measurable G → (∀ r, 0 ≤ G r) → ∀ s : ℝ, 0 < s →
  ∫⁻ x : E3, ENNReal.ofReal (G ((π ^ ((3 : ℝ) / 2) * s ^ 3)⁻¹ * Real.exp (-‖x‖ ^ 2 / s ^ 2)))
    = ENNReal.ofReal (2 / (Real.sqrt π * (π ^ ((3 : ℝ) / 2) * s ^ 3)⁻¹)) *
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (G ((π ^ ((3 : ℝ) / 2) * s ^ 3)⁻¹ * Real.exp (-u)) * Real.sqrt u)

/-- AA-2-5 (AA L63–65), class B, not completed. Missing step: the change of variables
a = a_* e^z, w = z − u in the improper integral (E3 → E4). -/
def AA_2_5_goal : Prop := ∀ (G : ℝ → ℝ) (V aS : ℝ), Measurable G → (∀ r, 0 ≤ G r) → 0 < aS →
  (∀ a > 0, IntegrableOn (fun u => G (a * Real.exp (-u)) * Real.sqrt u) (Ioi 0)) →
  (∀ a > 0, 2 / (Real.sqrt π * a) * ∫ u in Ioi (0 : ℝ), G (a * Real.exp (-u)) * Real.sqrt u = V) →
  ∀ z : ℝ, ∫ w in Iio z, G (aS * Real.exp w) * Real.sqrt (z - w) = Real.sqrt π / 2 * V * aS * Real.exp z

/-- AA-2-6 (AA L67–69), class B, not completed: the kernel identity (a Beta integral B(3/2, 1/2)),
the exponential integral (Γ(1/2) = √π) and E5 by Tonelli. Missing steps: the substitution
z = w + (x − w)sin²φ for the kernel, and the Tonelli exchange for nonnegative H. -/
def AA_2_6_goal : Prop :=
  (∀ w x : ℝ, w < x → ∫ z in w..x, Real.sqrt (z - w) / Real.sqrt (x - z) = π / 2 * (x - w)) ∧
  (∀ x : ℝ, ∫ z in Iio x, Real.exp z / Real.sqrt (x - z) = Real.sqrt π * Real.exp x) ∧
  ∀ (H : ℝ → ℝ) (C : ℝ), Measurable H → (∀ w, 0 ≤ H w) →
    (∀ z, IntegrableOn (fun w => H w * Real.sqrt (z - w)) (Iio z)) →
    (∀ z, ∫ w in Iio z, H w * Real.sqrt (z - w) = Real.sqrt π / 2 * C * Real.exp z) →
    ∀ x, ∫ w in Iio x, H w * (x - w) = C * Real.exp x

/-- AA-2-7 (AA L71–73), class B, not completed. Missing step: differentiate x ↦ ∫_{−∞}^x H(w)(x − w)dw
twice (Lebesgue differentiation for locally integrable H) and the substitution r = a_*e^w. -/
def AA_2_7_goal : Prop := ∀ (H : ℝ → ℝ) (C : ℝ), Measurable H → (∀ w, 0 ≤ H w) →
  (∀ x, IntegrableOn (fun w => H w * (x - w)) (Iio x)) →
  (∀ x, ∫ w in Iio x, H w * (x - w) = C * Real.exp x) → ∀ᵐ w, H w = C * Real.exp w

open BornExponent in
/-- AA-2-8 (AA L77–79), class B, not completed. Missing step: the coarea step "on the shell the
intensity has nonzero radial derivative, so the preimage of a null set of intensities is null"
(the in-domain identity of the contract) and the radial integral of E3. -/
def AA_2_8_goal : Prop := ∀ (G : ℝ → ℝ) (V r₀ R₁ R₂ : ℝ) (p : ℝ → ℝ), Measurable G → (∀ r, 0 ≤ G r) →
  Plateau r₀ R₁ R₂ p → (∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), G r = V * r) → G 0 = 0 →
  ∫ x : E3, G (p ‖x‖) = V + (volume (Metric.ball (0 : E3) R₁)).toReal * (G r₀ - V * r₀)

open BornExponent in
/-- AA-2-9 (AA L81–85), class C-ML (E-51): documented target (contract D.7). AA-2-10, AA-2-11 and
AA-2-12 are certified conditional on it (AA-2-10 takes V[ψ₀] = V as `hcons`). -/
def AA_2_9_goal : Prop := ∀ (κ : ℝ), 0 < κ → ∀ (Ψ : FreeEvolution κ), HasCompactSupport (Ψ.ψ 0) →
  (∀ x y : E3, ‖x‖ = ‖y‖ → Ψ.ψ 0 x = Ψ.ψ 0 y) → Ψ.ψ 0 ≠ 0 → ∀ t : ℝ, 0 < t →
  AnalyticOnNhd ℝ (fun x : E3 => Complex.normSq (Ψ.ψ t x)) univ ∧
    (∀ x y : E3, ‖x‖ = ‖y‖ → Complex.normSq (Ψ.ψ t x) = Complex.normSq (Ψ.ψ t y)) ∧
    (∃ x y, Complex.normSq (Ψ.ψ t x) ≠ Complex.normSq (Ψ.ψ t y)) ∧
    ∀ e : E3, ‖e‖ = 1 → ∀ ρ₀ : ℝ, 0 < ρ₀ →
      ∀ᶠ ρ in 𝓝[≠] ρ₀, deriv (fun ρ : ℝ => Complex.normSq (Ψ.ψ t (ρ • e))) ρ ≠ 0

/-- AA-3-1 (AA L103–105), class B, not completed. Missing step: sets B of every volume |B| = A⁻² in
E3 (balls of the right radius) and the lintegral of an indicator-valued integrand. -/
def AA_3_1_goal : Prop := ∀ (F : ℝ → ℝ) (V : ℝ), Measurable F → (∀ A, 0 ≤ F A) → 0 < V →
  (∀ A > 0, ∀ B : Set E3, MeasurableSet B → volume B < ⊤ → (volume B).toReal = A⁻¹ ^ 2 →
    ∫⁻ x, ENNReal.ofReal (F ‖B.indicator (fun _ => (A : ℂ)) x‖) = ENNReal.ofReal V) →
  F 0 = 0 ∧ ∀ A > 0, F A = V * A ^ 2

open BornExponent in
/-- AA-3-2 (ii) (AA L107), class B, not completed. Missing step: ∫n_s² over E3 (a Gaussian integral,
`gauss3`) and a point pair with equal amplitudes; part (i) is certified (`AA_3_2_i`). -/
def AA_3_2_ii_goal : Prop := ∀ V : ℝ, 0 < V → ∃ (s₁ s₂ : ℝ) (x₁ x₂ : E3), 0 < s₁ ∧ 0 < s₂ ∧
  nS s₁ x₁ = nS s₂ x₂ ∧ V * nS s₁ x₁ ^ 2 / ∫ y, nS s₁ y ^ 2 ≠ V * nS s₂ x₂ ^ 2 / ∫ y, nS s₂ y ^ 2

/-- AA-3-3 (AA L111–113), class B, not completed. Missing step: the derivative of
x ↦ √n(x)e^{iθ(x)} in a coordinate direction (product rule for ℂ-valued maps on E3, `HasFDerivAt.cexp`,
`Real.sqrt` at n > 0) and Im(z̄ z') for z = √n e^{iθ}. Needs P-AA-REALU (E-18) only through W6-1-5. -/
def AA_3_3_goal : Prop := ∀ (n θ : E3 → ℝ), ContDiff ℝ 1 n → ContDiff ℝ 1 θ → (∀ x, 0 < n x) →
  ∀ (x : E3) (k : Fin 3),
    ((starRingEnd ℂ) ((Real.sqrt (n x) : ℂ) * Complex.exp (Complex.I * θ x)) *
      dx (fun y => (Real.sqrt (n y) : ℂ) * Complex.exp (Complex.I * θ y)) k x).im
      = n x * fderiv ℝ θ x (EuclideanSpace.single k 1)

-- AA-3-4 (AA L115–117), class B, not completed: differentiation under the integral sign with the
-- domination `hdom` and whole-space integration by parts (contract D.7 signature, kept there).
-- AA-3-5 (AA L119), class B, not completed: the bump-function argument (needs AA-3-4).
-- AA-3-6 (AA L123–125), class B, not completed: the pointwise product rule in coordinates.
/-- AA-3-6, stated: Eq. (E15) pointwise under P-AA-TRANS's continuity form. -/
def AA_3_6_goal : Prop := ∀ (G : ℝ → ℝ) (n : ℝ → E3 → ℝ) (v : ℝ → E3 → E3), ContDiff ℝ 1 G →
  ContDiff ℝ 1 (fun p : ℝ × E3 => n p.1 p.2) → ContDiff ℝ 1 (fun p : ℝ × E3 => v p.1 p.2) →
  (∀ t x, deriv (fun s => n s x) t = -∑ k, fderiv ℝ (fun y => n t y * v t y k) x (EuclideanSpace.single k 1)) →
  ∀ (t : ℝ) (x : E3), deriv (fun s => G (n s x)) t +
      ∑ k, fderiv ℝ (fun y => G (n t y) * v t y k) x (EuclideanSpace.single k 1)
    = (G (n t x) - n t x * deriv G (n t x)) * ∑ k, fderiv ℝ (fun y => v t y k) x (EuclideanSpace.single k 1)

/-! ## OverlapCurved (AB)

Appendix B's goals are in `Gemini.B.OverlapCurvedTargets` (the AB block, msg_825):
AB-9-1's ψ-conjunct (class B, not completed) and the C-ML claims AB-2-1, AB-4-1, AB-5-4 (kernel),
AB-5-5, AB-7-3. AB-4-2, 5-1, 5-2, 6-2, 7-1, 7-2, 9-3 and AB-9-1's Φ-conjunct are certified in
`Gemini.B.OverlapCurved`. -/

/-! ## JointMetric (AE): of general relativity's kind, kept as the comparison (status note, msg_815) -/

open JointMetric in
/-- AE-3-1 (AE L50–62), class B, not completed. Missing steps: the derivative in ε of the action
(dominated by compact support), integration by parts in each coordinate of ℝ⁴ against
√−g g^{μν}∂_νϕ (differentiability of g⁻¹ and √−g from det g < 0), and the fundamental lemma.
Status (msg_815): the comparison construction's mathematics, not this model's claim. -/
def AE_3_1_goal : Prop := ∀ (g : X4 → Matrix (Fin 4) (Fin 4) ℝ), (∀ μ ν, ContDiff ℝ 1 (fun x => g x μ ν)) →
  (∀ x, (g x).transpose = g x) → (∀ x, (g x).det < 0) → ∀ (γc : ℝ) (V : ℝ → ℝ → ℝ),
  ContDiff ℝ 1 (fun p : ℝ × ℝ => V p.1 p.2) → ∀ (φ₁ φ₂ : X4 → ℝ), ContDiff ℝ 2 φ₁ → ContDiff ℝ 2 φ₂ →
  (∀ δ₁ δ₂ : X4 → ℝ, ContDiff ℝ ⊤ δ₁ → ContDiff ℝ ⊤ δ₂ → HasCompactSupport δ₁ → HasCompactSupport δ₂ →
    HasDerivAt (fun ε : ℝ => ∫ x, (Lag g γc V (φ₁ + ε • δ₁) (φ₂ + ε • δ₂) x - Lag g γc V φ₁ φ₂ x)
      * sqrtmg g x) 0 0) →
  ∀ x, box g φ₁ x + γc * box g φ₂ x + deriv (fun s => V s (φ₂ x)) (φ₁ x) = 0 ∧
    box g φ₂ x + γc * box g φ₁ x + deriv (fun s => V (φ₁ x) s) (φ₂ x) = 0

/-- AE-4-1 (AE L84–86), class B, not completed. Missing step: Jacobi's formula
d/dε det((Gi + εh)⁻¹)|₀ = −det(Gi⁻¹) tr(Gi⁻¹⁻¹… ) in mathlib's form (`Matrix.det` along a line:
`Matrix.det_one_add_X_smul` / its derivative) and the chain rule through Real.sqrt. -/
def AE_4_1_goal : Prop := ∀ (Gi h dL : Matrix (Fin 4) (Fin 4) ℝ), IsUnit Gi.det → (Gi⁻¹).det < 0 →
  h.transpose = h → ∀ (Lf : Matrix (Fin 4) (Fin 4) ℝ → ℝ),
  HasDerivAt (fun ε : ℝ => Lf (Gi + ε • h)) (∑ μ, ∑ ν, h μ ν * dL μ ν) 0 →
  HasDerivAt (fun ε : ℝ => Real.sqrt (-((Gi + ε • h)⁻¹).det) * Lf (Gi + ε • h))
    (Real.sqrt (-(Gi⁻¹).det) * ∑ μ, ∑ ν, h μ ν * (dL μ ν - 1 / 2 * Gi⁻¹ μ ν * Lf Gi)) 0

-- AE-6-2 (AE L138–142), class C-ML (E-54) with UD (E-37): "strictly hyperbolic" is not defined in
-- AE; its finite algebra is certified (`JointMetric.AE_6_2_algebra`). No goal is stated: the term
-- is not defined and inventing it is forbidden.

/-! ## Coverage (AF) -/

/-- AF-7-2 (AF L290–314), class B, not completed (`Coverage.AF_7_2_stmt` is this statement; AF-7-3
and AF-8-5 are certified conditional on it). Missing step: the energy identity (34)
∫|∇w|² + 2πκ∫ew² = 0 for w = u₁ − u₂ with the boundary term vanishing; on ℝ³ it needs a cutoff
χ_R with whole-space integration by parts and the decay `hdecay` (‖x‖²|∇u| → 0) to send the shell
term to 0, or the divergence theorem on balls (E-50). -/
def AF_7_2_goal : Prop := Coverage.AF_7_2_stmt

/-- AF-12-3 (AF L528–531), class A, not completed. Missing step: |S_i| ≤ q/2 for a normalized joint
array of n slots, i.e. the reduced 2×2 density matrix of slot i has Bloch vector of norm ≤ 1
(|ρ₀₁|² ≤ ρ₀₀ρ₁₁ by Cauchy–Schwarz after pairing a with update a i 1); then the triangle inequality. -/
def AF_12_3_goal : Prop := ∀ (n : ℕ) (q : ℝ) (c : (Fin n → Fin 2) → ℂ), 0 < q → Coverage.ip c c = 1 →
  (∀ i, ∑ k, Coverage.Sread q i c k ^ 2 ≤ (q / 2) ^ 2) ∧
    ∑ k, (∑ i, Coverage.Sread q i c k) ^ 2 ≤ (n * q / 2) ^ 2

/-- AF-12-1 (AF L500–507), class B, not completed. Missing step: the derivative of the quadratic
readouts along (II.8) and the slot Pauli algebra [nσ, σ_k] = 2i(n × σ)_k on slot 1 (slots i > 1
commute with K(R)). Uses `Coverage.hasDerivAt_ip` and `Coverage.slotAct_mul`. -/
def AF_12_1_goal : Prop := ∀ (n : ℕ) (hn : 0 < n) (q Ω Γc : ℝ) (nv : ℝ → Fin 3 → ℝ)
  (c : ℝ → (Fin n → Fin 2) → ℂ),
  (∀ τ, HasDerivAt c (-Complex.I • Coverage.KR Ω Γc ⟨0, hn⟩ (nv τ) (c τ)) τ) → ∀ τ : ℝ,
  HasDerivAt (fun s => Coverage.Sread q ⟨0, hn⟩ (c s))
      (-Γc • crossProduct (nv τ) (Coverage.Sread q ⟨0, hn⟩ (c τ))) τ ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → HasDerivAt (fun s => Coverage.Sread q i (c s)) 0 τ) ∧
    HasDerivAt (fun s => Coverage.ip (c s) (c s)) 0 τ

-- AF-2-1, AF-2-3 (AF L42–72), class B, not completed: linearity of the explicit operator (1) and
-- the curvature commutator need the differentiability of every coefficient (f, √|h|, h^{ij}, A_i)
-- and the symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`); contract D.10 signatures.
-- AF-2-4, AF-5-2, AF-E4-1 (AF L75, L209–215, L1059–1078), class B, not completed: uniqueness (and,
-- for AF-5-2, global existence) of solutions of linear ODEs with continuous coefficients, via
-- `ODE_solution_unique_of_mem_Icc` on compact intervals with a Lipschitz bound of mulVec.
-- AF-3-1, AF-3-2, AF-A-1, AF-A-2 (AF L92–116, L895–907), class B, not completed: product and chain
-- rules for matrix-valued frames (entrywise `Ud`) and the derivative of U†U = 1.
-- AF-6-2, AF-6-3 (AF L249–264), class B, not completed: the energy balance with time-dependent K
-- (as AF_6_1 with the product rule for K(τ)b(τ)); Hamilton's identity via the chain rule on
-- (Fin m → ℝ) × (Fin m → ℝ) and an explicit nonlinear conserving flow.
-- AF-11-2 (AF L442–451), class B, not completed: invariance of range Π under e^{−iKt} ⟺ (1−Π)KΠ = 0
-- (`NormedSpace.exp` takes no field argument at the pinned mathlib; the contract's signature must
-- be restated with a local normed-algebra instance on matrices).
-- AF-12-4 (AF L534), class B, not completed: global existence and uniqueness for the coupled C1
-- system (Picard–Lindelöf with the a-priori bounds (II.13)).
-- AF-14-4, AF-14-5, AF-7-6 (AF L351, L752–761), class B, conditional on AF-14-3 (C-ML): the bound
-- of K_e, the contraction in the bounded continuous functions (`ContractingWith` on
-- `BoundedContinuousFunction E3 ℝ`, which needs the continuity of K_e v) and the positivity of the
-- residual (37); not completed.

/-- AF-14-2 (AF L736–741), class C-ML (E-49): documented target. -/
def AF_14_2_goal : Prop := ∀ (κ : ℝ), 0 < κ → ∀ (e : E3 → ℝ), ContDiff ℝ 1 e → (∀ x, 0 ≤ e x) →
  (∃ C a, 0 < a ∧ ∀ x, e x ≤ C * Real.exp (-a * ‖x‖ ^ 2)) → ∀ (u : E3 → ℝ), Continuous u →
  (∃ C, ∀ x, |u x| ≤ C) →
  ((ContDiff ℝ 2 u ∧ (∀ x, lap3 u x = 2 * π * κ * e x * u x) ∧ Tendsto u (cocompact E3) (𝓝 1)) ↔
    ∀ x, u x = 1 - κ / 2 * ∫ y, e y * u y / ‖x - y‖)

/-- AF-14-3 (AF L743–749), class C-ML (E-49): documented targets (II.31): the Gaussian potential,
its centre value and its supremum. AF-14-4, AF-14-5, AF-7-6, AF-15-6's meaning and AF-14-7's clock
bound rest on it. -/
def AF_14_3_goal : Prop := ∀ σ : ℝ, 0 < σ →
  (∀ x : E3, x ≠ 0 → ∫ y, Coverage.pσ σ y / ‖x - y‖ = erf (‖x‖ / (Real.sqrt 2 * σ)) / ‖x‖) ∧
  (∫ y, Coverage.pσ σ y / ‖y‖ = Real.sqrt (2 / π) / σ) ∧
  ∀ x : E3, ∫ y, Coverage.pσ σ y / ‖x - y‖ ≤ Real.sqrt (2 / π) / σ

/-- AF-14-6 (AF L761), class C-ML (E-49): documented target (regularity of the Newtonian potential). -/
def AF_14_6_goal : Prop := ∀ (κ E σ : ℝ) (X : E3) (u : E3 → ℝ), 0 < κ → 0 < E → 0 < σ → Continuous u →
  (∃ C, ∀ x, |u x| ≤ C) → (∀ x, u x = 1 - κ / 2 * ∫ y, E * Coverage.pσ σ (y - X) * u y / ‖x - y‖) →
  ContDiff ℝ 2 u ∧ (∀ x, lap3 u x = 2 * π * κ * (E * Coverage.pσ σ (x - X)) * u x) ∧
    Tendsto u (cocompact E3) (𝓝 1)

-- AF-8-2 (C-PHASE's conditional uniform phase measure), AF-12-5 and AF-14-9 (FG1's H_on and
-- δH_on/δe = N, the derivation of (II.15)–(II.16)), AF-E9-1 (the conjunction on D_fin): class C-MD
-- (E-44). No goal: the terms are not defined in the package, and inventing them is forbidden.

end GUT.Targets
