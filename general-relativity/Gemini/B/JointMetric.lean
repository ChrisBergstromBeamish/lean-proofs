import Gemini.A.Defs
import Gemini.B.Data

/-!
# Gemini · B · JointMetric (contract D.9): Appendix E

Agent B, prompt 2 (GEM-2B). Certified module: no `sorry`, no `admit`, no `axiom`, no
trust-expanding step; every theorem ends with `#print axioms`.

Source: `edited_2026-11-29/Appendix_E__Determining_the_Shared_Metric_from_Joint_Wave_Response.md`
as changed in place on 29 November 2026 after the author's decisions (`msg_815`; EDITS.md §9).
Line numbers below are those of `source_markdown/`, as in the contract. In the current edited file
a status note is inserted at new L98–100, so every old line from L98 on is at old + 3 (L25 and
L129 also carry EDIT-1's changed wording; no equation changed).

**Status of what this module formalizes (the author, 29 November 2026, `msg_815`; the status note
at new AE L98, word for word):** "here the shared metric is set from the waves' gradients, and
Section 3 gives the waves hyperbolic equations with causal wave propagation, so in this appendix the
clocks and rulers change where and when the waves change, at the waves' finite speed. That is the
update law of general relativity's kind, finite-speed field dynamics for the metric, kept here as
the comparison. As this model's statement it would conflict with the same-T update premise (Curved
Space V3, Section 10.2, point 1), under which clocks and rulers change at once on the zero-momentum
T-slices. Its equations are kept unchanged."

So every theorem below is the mathematics of the comparison construction, not a claim of this
model. The premise that construction states is named here **P-AE-WAVEMETRIC** (L3, comparison;
general relativity's kind; IMPORT): *the metric changes where and when the waves change, at their
finite speed* (AE §§3 and 5 with the status note). It is not a hypothesis of any theorem below,
because none of them is about time: they are pointwise algebra at one event. Rule 8: the step at
which this construction parts from the model is the update law itself; under the model's same-T
update premise (P-CS-SAMET, update U.5) clocks and rulers change at once on the common T slices,
while P-AE-WAVEMETRIC has them follow the waves at the waves' speed. The burden is on that premise
of the comparison; the observation that could decide is the one named for P-L3-RET (contract B.7,
first row). And even inside the comparison construction, the step "M fixes g up to Ω²" fails as
printed (AE-5-4, E-14): M has rank at most 2.

Premises. P-AE-ACT (the action S with L = ½X₁₁ + ½X₂₂ + γX₁₂ − V, |γ| < 1; AE L31–45; L2, scalar
field theory, IMPORT) defines `Lof`, `dLof` and `Lag`. AE's energy conditions (P-L3-EC) are general
relativity's, comparison only (AE L129 as edited), and enter no statement here. Conservation in this
model is that of the complete closed-system energy and momentum (Curved Space V3, C1; AE L25 as
edited); the local covariant form ∇^μT_μν = 0 is general relativity's, comparison only, and enters
no statement here.

At a point the field gradients are covectors d₁, d₂ : Fin 4 → ℝ and the metric is a matrix g;
X_ab = g^{μν}∂_μϕ_a∂_νϕ_b (AE L34). `Tform` is the defining formula of AE L86, `Tdisp` the
expression AE displays at L94 and uses afterwards.

Predicted failures in this module (contract E.1): E-13 (AE-4-3) and E-14 (AE-5-4). Each is decided
here: the `_computed` relation and a witness against the printed one are proved; the printed
relation is kept as a `Prop` (`…_as_printed`) together with the proof of its negation.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Real Filter Topology MeasureTheory Set Matrix

namespace GUT.JointMetric
open Coord

/-- X_ab = g^{μν}∂_μϕ_a∂_νϕ_b (AE L34). -/
noncomputable def Xab (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (φa φb : X4 → ℝ) (x : X4) : ℝ :=
  ∑ μ, ∑ ν, ginv g x μ ν * pd φa μ x * pd φb ν x
/-- L = ½X₁₁ + ½X₂₂ + γX₁₂ − V (AE L42; P-AE-ACT). -/
noncomputable def Lag (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (γc : ℝ) (V : ℝ → ℝ → ℝ) (φ₁ φ₂ : X4 → ℝ)
    (x : X4) : ℝ :=
  1 / 2 * Xab g φ₁ φ₁ x + 1 / 2 * Xab g φ₂ φ₂ x + γc * Xab g φ₁ φ₂ x - V (φ₁ x) (φ₂ x)
/-- √−g. -/
noncomputable def sqrtmg (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) : ℝ := Real.sqrt (-(g x).det)
/-- □_g = (1/√−g)∂_μ(√−g g^{μν}∂_ν) (AE L62). -/
noncomputable def box (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (φ : X4 → ℝ) (x : X4) : ℝ :=
  (sqrtmg g x)⁻¹ * ∑ μ, pd (fun y => sqrtmg g y * ∑ ν, ginv g y μ ν * pd φ ν y) μ x

/-- L at a point, as a function of the inverse metric Gi (P-AE-ACT). -/
noncomputable def Lof (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (Gi : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  1 / 2 * (d₁ ⬝ᵥ (Gi *ᵥ d₁)) + 1 / 2 * (d₂ ⬝ᵥ (Gi *ᵥ d₂)) + γc * (d₁ ⬝ᵥ (Gi *ᵥ d₂)) - Vv
/-- ∂L/∂g^{μν} as AE L90 displays it. -/
noncomputable def dLof (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν =>
  1 / 2 * d₁ μ * d₁ ν + 1 / 2 * d₂ μ * d₂ ν + γc / 2 * (d₁ μ * d₂ ν + d₂ μ * d₁ ν)
/-- M_μν = Σ_{a,b} K_ab ∂_μϕ_a ∂_νϕ_b (AE L121). -/
noncomputable def Mkin (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν =>
  d₁ μ * d₁ ν + d₂ μ * d₂ ν + γc * (d₁ μ * d₂ ν + d₂ μ * d₁ ν)
/-- The defining formula of AE L86: T = −2 ∂L/∂g^{μν} + g_μν L. -/
noncomputable def Tform (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := (-2 : ℝ) • dLof γc d₁ d₂ + Lof γc Vv d₁ d₂ g⁻¹ • g
/-- The expression AE L94 displays and uses afterwards. -/
noncomputable def Tdisp (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := Mkin γc d₁ d₂ - Lof γc Vv d₁ d₂ g⁻¹ • g
/-- Tr(KX) = X₁₁ + X₂₂ + 2γX₁₂ (AE L119). -/
noncomputable def trKX (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  d₁ ⬝ᵥ (g⁻¹ *ᵥ d₁) + d₂ ⬝ᵥ (g⁻¹ *ᵥ d₂) + 2 * γc * (d₁ ⬝ᵥ (g⁻¹ *ᵥ d₂))

/-! ## Class A -/

/-- AE-3-2 (AE L64–71), class A: the two equations of AE-3-1 are K□Φ + V_,Φ = 0 with
K = [[1, γ], [γ, 1]]; here b = □_gΦ and v = V_,Φ at a point. -/
theorem AE_3_2 (γc b₁ b₂ v₁ v₂ : ℝ) :
    (b₁ + γc * b₂ + v₁ = 0 ∧ b₂ + γc * b₁ + v₂ = 0) ↔
      (!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![b₁, b₂] + ![v₁, v₂] = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- AE-3-3 (AE L73–76; RM L36, L71, L155–159), class A: det K = 1 − γ², positive for |γ| < 1,
and K·K⁻¹ = I with K⁻¹ = (1/(1 − γ²))[[1, −γ], [−γ, 1]]. -/
theorem AE_3_3 (γc : ℝ) (h : |γc| < 1) :
    (!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 - γc ^ 2 ∧ 0 < 1 - γc ^ 2 ∧
      (!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / (1 - γc ^ 2)) • !![1, -γc; -γc, 1]) = 1 := by
  have h1 : 0 < 1 - γc ^ 2 := by
    have := abs_lt.mp h
    nlinarith
  refine ⟨by simp [Matrix.det_fin_two_of]; ring, h1, ?_⟩
  have hne : (1 - γc ^ 2) ≠ 0 := ne_of_gt h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- AE-3-4 (AE L78–80), class A: □_gΦ = −K⁻¹V_,Φ, from AE-3-2 and AE-3-3. -/
theorem AE_3_4 (γc : ℝ) (h : |γc| < 1) (b v : Fin 2 → ℝ)
    (hK : (!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b + v = 0) :
    b = -(((1 / (1 - γc ^ 2)) • !![1, -γc; -γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  have h1 : 0 < 1 - γc ^ 2 := by
    have := abs_lt.mp h
    nlinarith
  have hne : (1 - γc ^ 2) ≠ 0 := ne_of_gt h1
  have hv : v = -((!![1, γc; γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hK
  subst hv
  rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]
  have hinv : ((1 / (1 - γc ^ 2)) • !![1, -γc; -γc, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1, γc; γc, 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [hinv, Matrix.one_mulVec]

/-- AE-4-2 (AE L88–90), class A: L is affine in the inverse metric, and its derivative along a
symmetric direction h is Σ h^{μν}(∂L/∂g^{μν}) with ∂L/∂g^{μν} as displayed (symmetrized). -/
theorem AE_4_2 (γc Vv ε : ℝ) (d₁ d₂ : Fin 4 → ℝ) (Gi h : Matrix (Fin 4) (Fin 4) ℝ)
    (hh : h.transpose = h) :
    Lof γc Vv d₁ d₂ (Gi + ε • h) = Lof γc Vv d₁ d₂ Gi + ε * ∑ μ, ∑ ν, h μ ν * dLof γc d₁ d₂ μ ν := by
  have hs : ∀ i j, h j i = h i j := fun i j => by
    have := congrFun (congrFun hh i) j
    simpa [Matrix.transpose_apply] using this
  simp only [Lof, dLof, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  ring

/-- AE-4-3 (AE L92–94), the relation as printed: substituting AE-4-2 into the defining formula
AE-4-1 gives the displayed T. Kept as a statement; it is false (`AE_4_3_as_printed_false`). -/
def AE_4_3_as_printed : Prop :=
  ∀ (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ),
    IsUnit g.det → Tform γc Vv d₁ d₂ g = Tdisp γc Vv d₁ d₂ g

/-- AE-4-3 (AE L92–94), class A, PF E-13, the computed relation: the defining formula gives the
negative of the displayed T, T_form = −T_disp. -/
theorem AE_4_3_computed (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hg : IsUnit g.det) : Tform γc Vv d₁ d₂ g = -Tdisp γc Vv d₁ d₂ g := by
  ext μ ν
  simp only [Tform, Tdisp, dLof, Mkin, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- AE-4-3, PF E-13, a witness against the printed relation: γ = 0, V = 0, ∂ϕ₁ = (0, 1, 0, 0),
∂ϕ₂ = 0, g = diag(−1, 1, 1, 1); the (1, 1) entries are −½ and +½. -/
theorem AE_4_3_as_printed_fails :
    Tform 0 0 ![0, 1, 0, 0] 0 (Matrix.diagonal ![-1, 1, 1, 1]) ≠
      Tdisp 0 0 ![0, 1, 0, 0] 0 (Matrix.diagonal ![-1, 1, 1, 1]) := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  have hinv : (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1])⁻¹ = Matrix.diagonal ![-1, 1, 1, 1] := by
    rw [Matrix.inv_eq_left_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp [Tform, Tdisp, dLof, Mkin, Lof, hinv, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h11
  norm_num at h11

/-- AE-4-3: the printed relation is false. -/
theorem AE_4_3_as_printed_false : ¬ AE_4_3_as_printed := by
  intro h
  refine AE_4_3_as_printed_fails (h 0 0 ![0, 1, 0, 0] 0 (Matrix.diagonal ![-1, 1, 1, 1]) ?_)
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- Helper (mathematics): for symmetric g, tr(g⁻¹M) = Tr(KX). -/
theorem trace_inv_mul_Mkin (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : g.transpose = g) : (g⁻¹ * Mkin γc d₁ d₂).trace = trKX γc d₁ d₂ g := by
  have hsi : (g⁻¹).transpose = g⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
  have hs' : ∀ i j, g⁻¹ j i = g⁻¹ i j := fun i j => by
    have := congrFun (congrFun hsi i) j
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.trace, Matrix.mul_apply, Mkin, Matrix.of_apply, trKX, dotProduct,
    Matrix.mulVec, Fin.sum_univ_four, Matrix.diag_apply]
  rw [hs' 0 1, hs' 0 2, hs' 0 3, hs' 1 2, hs' 1 3, hs' 2 3]
  ring

/-- AE-5-1 (AE L102–105), class A, for the displayed T: T = g^{μν}T_μν = −Tr(KX) + 4V
(four dimensions, g^{μν}g_μν = 4). For the defining formula's T the trace changes sign
(AE_4_3_computed). -/
theorem AE_5_1 (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det)
    (hs : g.transpose = g) : (g⁻¹ * Tdisp γc Vv d₁ d₂ g).trace = -trKX γc d₁ d₂ g + 4 * Vv := by
  have h1 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg
  rw [Tdisp, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, h1, Matrix.trace_smul,
    trace_inv_mul_Mkin γc d₁ d₂ g hs, Matrix.trace_one]
  simp only [Fintype.card_fin, Lof, trKX, smul_eq_mul]
  push_cast
  ring

/-- AE-5-2 (AE L107–109; RM L36, L161), class A, for the displayed T:
V = ¼T + ¼(X₁₁ + X₂₂ + 2γX₁₂). -/
theorem AE_5_2 (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det)
    (hs : g.transpose = g) :
    Vv = 1 / 4 * (g⁻¹ * Tdisp γc Vv d₁ d₂ g).trace + 1 / 4 * trKX γc d₁ d₂ g := by
  rw [AE_5_1 γc Vv d₁ d₂ g hg hs]; ring

/-- AE-5-3 (AE L111–121), class A, for the displayed T:
M_μν = T_μν − ¼g_μνT + ¼g_μνTr(KX) = Σ K_ab ∂_μϕ_a∂_νϕ_b. -/
theorem AE_5_3 (γc Vv : ℝ) (d₁ d₂ : Fin 4 → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det)
    (hs : g.transpose = g) :
    Tdisp γc Vv d₁ d₂ g - (1 / 4 * (g⁻¹ * Tdisp γc Vv d₁ d₂ g).trace) • g + (1 / 4 * trKX γc d₁ d₂ g) • g
      = Mkin γc d₁ d₂ := by
  rw [AE_5_1 γc Vv d₁ d₂ g hg hs]
  ext μ ν
  simp only [Tdisp, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Lof, trKX]
  ring

/-- AE-5-4 (AE L15, L23, L123–125), the relation as printed: M_μν has rank 4 for some admitted
data ("a complete rank-4 non-degenerate tensor frame"). Kept as a statement; it is false
(`AE_5_4_as_printed_fails`). UD: M^(ortho) is not defined in AE. -/
def AE_5_4_as_printed : Prop := ∃ (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ), |γc| < 1 ∧ (Mkin γc d₁ d₂).rank = 4

/-- AE-5-4, class A, PF E-14, the computed relation: M = Σ K_ab ∂ϕ_a ⊗ ∂ϕ_b is built from two
covectors, so rank M ≤ 2 for every γ and every pair of gradients. -/
theorem AE_5_4_computed (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ) : (Mkin γc d₁ d₂).rank ≤ 2 := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun μ a => ![d₁ μ, d₂ μ] a
  let B : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun a ν => ![d₁ ν + γc * d₂ ν, d₂ ν + γc * d₁ ν] a
  have hAB : Mkin γc d₁ d₂ = A * B := by
    ext μ ν
    simp [Mkin, A, B, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hAB]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width A
    _ = 2 := Fintype.card_fin 2

/-- AE-5-4, PF E-14: no γ and no pair of gradients gives rank 4. -/
theorem AE_5_4_as_printed_fails : ¬ ∃ (γc : ℝ) (d₁ d₂ : Fin 4 → ℝ), (Mkin γc d₁ d₂).rank = 4 := by
  rintro ⟨γc, d₁, d₂, h⟩
  have := AE_5_4_computed γc d₁ d₂
  omega

/-- AE-5-4: the printed relation is false. -/
theorem AE_5_4_as_printed_false : ¬ AE_5_4_as_printed := by
  rintro ⟨γc, d₁, d₂, -, h⟩
  exact AE_5_4_as_printed_fails ⟨γc, d₁, d₂, h⟩

/-- AE-6-2 (AE L138–142), the finite algebra only: 1 − γ² > 0 ⟺ −1 < γ < 1. The claim itself
(the equivalence with "strictly hyperbolic") is class C-ML (E-54) and needs a definition (UD
E-37); its goal is in `Gemini.B.Targets`. -/
theorem AE_6_2_algebra (γc : ℝ) : 0 < 1 - γc ^ 2 ↔ -1 < γc ∧ γc < 1 := by
  constructor
  · intro h; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; nlinarith

/-- AE-8-1 (AE L158–242), class A: the script's data (generated from AE L168–184 into
`Gemini.B.Data`), in exact rationals: ¼tr(g⁻¹T) + ¼(X₁₁ + X₂₂ + 2γX₁₂) = V. As in the script,
g⁻¹ is the same diagonal as g. This is AE-5-2 at these data; it checks nothing of AE-5-4.
A numerical check at one data point, not a proof over a domain (AE_5_2 is the general proof). -/
theorem AE_8_1 :
    let g : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal BData.ae_gdiag
    let d₁ : Fin 4 → ℚ := BData.ae_d1
    let d₂ : Fin 4 → ℚ := BData.ae_d2
    let γc : ℚ := BData.ae_gamma
    let X := fun a b : Fin 4 → ℚ => a ⬝ᵥ (g *ᵥ b)
    let L := 1 / 2 * X d₁ d₁ + 1 / 2 * X d₂ d₂ + γc * X d₁ d₂ - BData.ae_V
    let T := Matrix.of (fun μ ν => d₁ μ * d₁ ν + d₂ μ * d₂ ν + γc * (d₁ μ * d₂ ν + d₂ μ * d₁ ν)) - L • g
    1 / 4 * (g * T).trace + 1 / 4 * (X d₁ d₁ + X d₂ d₂ + 2 * γc * X d₁ d₂) = BData.ae_V := by
  intro g d₁ d₂ γc X L T
  simp only [g, d₁, d₂, γc, X, L, T, BData.ae_gdiag, BData.ae_d1, BData.ae_d2, BData.ae_gamma,
    BData.ae_V, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four,
    dotProduct, Matrix.mulVec, Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.diagonal_apply]
  norm_num

end GUT.JointMetric

#print axioms GUT.JointMetric.AE_3_2
#print axioms GUT.JointMetric.AE_3_3
#print axioms GUT.JointMetric.AE_3_4
#print axioms GUT.JointMetric.AE_4_2
#print axioms GUT.JointMetric.AE_4_3_computed
#print axioms GUT.JointMetric.AE_4_3_as_printed_fails
#print axioms GUT.JointMetric.AE_4_3_as_printed_false
#print axioms GUT.JointMetric.trace_inv_mul_Mkin
#print axioms GUT.JointMetric.AE_5_1
#print axioms GUT.JointMetric.AE_5_2
#print axioms GUT.JointMetric.AE_5_3
#print axioms GUT.JointMetric.AE_5_4_computed
#print axioms GUT.JointMetric.AE_5_4_as_printed_fails
#print axioms GUT.JointMetric.AE_5_4_as_printed_false
#print axioms GUT.JointMetric.AE_6_2_algebra
#print axioms GUT.JointMetric.AE_8_1
