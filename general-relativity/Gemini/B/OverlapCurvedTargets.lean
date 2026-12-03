import Gemini.B.OverlapCurved

/-!
# Gemini · B · OverlapCurvedTargets (NOT certified): the goals of Appendix B's block

Agent B. Each `def <Name>_goal : Prop` states a claim of Appendix B not certified in
`Gemini.B.OverlapCurved`, with its claim ID, source location and the exact missing step. Nothing
here is proved, and no certified theorem takes any of these as a hypothesis.
-/

open Real Filter Topology MeasureTheory Set

namespace GUT.OverlapCurvedTargets
open OverlapCurved

/-- AB-9-1 (AB L155–159), class B, the second conjunct (the first is certified as
`OverlapCurved.AB_9_1_phi`): varying ψ* in the action S (P-AB-ACT) yields the Schrödinger–Poisson
equation iħ∂_tψ = −(ħ²/2m)Δ_γψ + mΦψ. Test functions are C^∞ (D31).

Not completed in this run. The exact remaining step: for a real C^∞ compactly supported η on ℝ × E3,
take δ = η and δ = iη in `hstatψ`; expand actDens(ψ + εδ) − actDens(ψ) = εL + ε²Q pointwise (the
kinetic term gives −ħ(ηb_t − η_t b), resp. −ħ(aη_t − ηa_t), with a = Re ψ, b = Im ψ; the gradient term
−(ħ²/m)γ^{ij}∂_iη∂_j a, resp. ∂_j b; the potential −2mΦaη, resp. −2mΦbη); integrate by parts in the
time direction (1, 0) of ℝ × E3 (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, with
deriv (fun s => G (s, x)) t = fderiv G (t, x) (1, 0)) and in the space directions as in AB-9-3; then
∫η√γ Re R = ∫η√γ Im R = 0 with R = iħψ̇ + (ħ²/2m)Δ_γψ − mΦψ, and `eq_zero_of_test_st` gives R = 0.
All the shared steps exist in `Gemini.B.OverlapCurved` (slice_fderiv, wgrad_st_contDiff,
eq_zero_of_test_st, the IBP lemma); no physical premise is missing. -/
def AB_9_1_psi_goal : Prop :=
  ∀ (g : SpatialMetric), (∀ x, (g.γ x).PosDef) → ∀ (ħ m lam : ℝ), 0 < m → 0 < lam →
  ∀ (ψ : ℝ → E3 → ℂ) (Φ : ℝ → E3 → ℝ),
  ContDiff ℝ 2 (fun p : ℝ × E3 => ψ p.1 p.2) → ContDiff ℝ 2 (fun p : ℝ × E3 => Φ p.1 p.2) →
  (∀ δ : ℝ → E3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E3 => δ p.1 p.2) →
    HasCompactSupport (fun p : ℝ × E3 => δ p.1 p.2) →
    HasDerivAt (fun ε : ℝ => ∫ p : ℝ × E3, (actDens g ħ m lam (ψ + ε • δ) Φ p.1 p.2
      - actDens g ħ m lam ψ Φ p.1 p.2) * sqrtg g p.2) 0 0) →
  ∀ t x, Complex.I * ħ * deriv (fun s => ψ s x) t
    = -(ħ ^ 2 / (2 * m)) * lapGC g (ψ t) x + m * Φ t x * ψ t x

/-- AB-5-5 (AB L87), class C-ML (E-49): the fundamental solution of the Laplacian on ℝ³, in the
weak form (mathlib lacks the potential theory of ℝ³: −Δ(1/(4π|x − y|)) = δ_y). -/
def AB_5_5_goal : Prop := ∀ (y : E3) (φ : E3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
  ∫ x, 1 / (4 * π * ‖x - y‖) * -lap3 φ x = φ y

-- AB-5-4 (AB L83–85), class C-ML (E-49): the existence, uniqueness and symmetry of the Green kernel
-- K_γ of Δ_γ on (Σ, γ) under P-AB-DOMAIN (a noncompact asymptotically Euclidean manifold with
-- decaying Green function, or a domain with homogeneous Dirichlet conditions). Its double-integral
-- step is certified (`OverlapCurved.AB_5_4_fubini`).
-- AB-2-1 (AB L45), class C-ML (E-48): ∫Δ_γΦ dV_γ = 0 on a closed Riemannian 3-manifold (mathlib has
-- no integration on closed manifolds).
-- AB-4-1 (AB L57–59), class C-ML (E-48, E-50): the first variation with its boundary term on a
-- domain with boundary (the divergence theorem on such a domain).
-- AB-7-3 (AB L127), class C-ML (E-48): the covariant gradient with the Levi-Civita connection of γ;
-- in flat coordinates the identity is class B.

end GUT.OverlapCurvedTargets
