import Gemini.A.Lemmas

/-!
# Gemini · A · Curv: the package's coordinate curvature formulas for diagonal metrics

Mathematics only (P-MATH-COORD: Γ from AC L57, the Riemann tensor from AC L67 = C2 L165); no
claim of the package is stated here. Certified: no `sorry`, no axiom.

For a diagonal metric g = diag(d₀, d₁, d₂, d₃) whose entries are products
dᵢ(y) = Aᵢ(y₀)·Bᵢ(y₁)·Cᵢ(y₂), the theorem `Riem_prod` evaluates the package's coordinate Riemann
tensor `Coord.Riem` at a point in closed form (`RiemF`), from the single-variable derivatives of
A, B, C. The concrete metrics of the package (`Coord.exterior`, `Coord.staticNl`,
`Coord.staticAB`, `Coord.flrw`, …) are of this form.
-/

open Real Filter Topology Set

set_option linter.unusedVariables false

namespace GUT.Curv
open Coord

/-! ### Partial derivatives -/

theorem pd_of_hasFDerivAt {f : X4 → ℝ} {f' : X4 →L[ℝ] ℝ} {x : X4} (h : HasFDerivAt f f' x) (μ : Fin 4) :
    pd f μ x = f' (Pi.single μ 1) := by
  unfold pd; rw [h.fderiv]

/-- The coordinate projection y ↦ y i as a continuous linear map. -/
noncomputable def prj (i : Fin 4) : X4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

theorem prj_apply (i : Fin 4) (v : X4) : prj i v = v i := rfl

/-- The product of three single-coordinate functions, and its partial derivatives. -/
theorem hasFDerivAt_prod3 {a b c : ℝ → ℝ} {a1 b1 c1 : ℝ} {y : X4}
    (ha : HasDerivAt a a1 (y 0)) (hb : HasDerivAt b b1 (y 1)) (hc : HasDerivAt c c1 (y 2)) :
    HasFDerivAt (fun z : X4 => a (z 0) * b (z 1) * c (z 2))
      ((a1 * b (y 1) * c (y 2)) • prj 0 + (a (y 0) * b1 * c (y 2)) • prj 1 +
        (a (y 0) * b (y 1) * c1) • prj 2) y := by
  have h0 : HasFDerivAt (fun z : X4 => a (z 0)) (a1 • prj 0) y :=
    ha.comp_hasFDerivAt y (prj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : X4 => b (z 1)) (b1 • prj 1) y :=
    hb.comp_hasFDerivAt y (prj 1).hasFDerivAt
  have h2 : HasFDerivAt (fun z : X4 => c (z 2)) (c1 • prj 2) y :=
    hc.comp_hasFDerivAt y (prj 2).hasFDerivAt
  have h : HasFDerivAt (fun z : X4 => a (z 0) * b (z 1) * c (z 2))
      ((a (y 0) * b (y 1)) • (c1 • prj 2) + c (y 2) • ((a (y 0)) • (b1 • prj 1) + b (y 1) • (a1 • prj 0))) y :=
    (h0.mul h1).mul h2
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, prj_apply]
  ring

/-- The three-factor partial: index 0, 1, 2 differentiate the factor of that coordinate. -/
noncomputable def p3 (a b c a1 b1 c1 : ℝ) (μ : Fin 4) : ℝ :=
  if μ = 0 then a1 * b * c else if μ = 1 then a * b1 * c else if μ = 2 then a * b * c1 else 0

theorem pd_prod3 {a b c : ℝ → ℝ} {a1 b1 c1 : ℝ} {y : X4}
    (ha : HasDerivAt a a1 (y 0)) (hb : HasDerivAt b b1 (y 1)) (hc : HasDerivAt c c1 (y 2)) (μ : Fin 4) :
    pd (fun z : X4 => a (z 0) * b (z 1) * c (z 2)) μ y = p3 (a (y 0)) (b (y 1)) (c (y 2)) a1 b1 c1 μ := by
  rw [pd_of_hasFDerivAt (hasFDerivAt_prod3 ha hb hc)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, prj_apply, p3]
  fin_cases μ <;> simp

theorem pd_add {f g : X4 → ℝ} {x : X4} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (μ : Fin 4) : pd (fun y => f y + g y) μ x = pd f μ x + pd g μ x := by
  unfold pd; rw [fderiv_fun_add hf hg]; rfl

theorem pd_sub {f g : X4 → ℝ} {x : X4} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (μ : Fin 4) : pd (fun y => f y - g y) μ x = pd f μ x - pd g μ x := by
  unfold pd; rw [fderiv_fun_sub hf hg]; rfl

theorem pd_mul {f g : X4 → ℝ} {x : X4} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (μ : Fin 4) : pd (fun y => f y * g y) μ x = f x * pd g μ x + g x * pd f μ x := by
  unfold pd; rw [fderiv_fun_mul hf hg]; simp [smul_eq_mul]

theorem pd_const_mul {f : X4 → ℝ} {x : X4} (k : ℝ) (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    pd (fun y => k * f y) μ x = k * pd f μ x := by
  unfold pd; rw [fderiv_const_mul hf]; simp [smul_eq_mul]

theorem pd_inv {f : X4 → ℝ} {x : X4} (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0) (μ : Fin 4) :
    pd (fun y => (f y)⁻¹) μ x = -(pd f μ x) / f x ^ 2 := by
  have h := (hasDerivAt_inv h0).comp_hasFDerivAt x hf.hasFDerivAt
  have h' : HasFDerivAt (fun y => (f y)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) x := h
  unfold pd
  rw [h'.fderiv]
  simp [smul_eq_mul]
  ring

theorem pd_const (k : ℝ) (x : X4) (μ : Fin 4) : pd (fun _ => k) μ x = 0 := by
  unfold pd; simp

/-! ### The diagonal metric and its Christoffel symbols -/

/-- The diagonal metric with entries d y i. -/
noncomputable def gD (d : X4 → Fin 4 → ℝ) : X4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun y => Matrix.diagonal (d y)

theorem ginv_gD (d : X4 → Fin 4 → ℝ) {x : X4} (hne : ∀ i, d x i ≠ 0) :
    ginv (gD d) x = Matrix.diagonal (fun i => (d x i)⁻¹) := by
  unfold ginv gD
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (hne i)

theorem pd_entry (d : X4 → Fin 4 → ℝ) (b n m : Fin 4) (x : X4) :
    pd (fun y => gD d y b n) m x = if b = n then pd (fun y => d y b) m x else 0 := by
  by_cases h : b = n
  · subst h; simp [gD, Matrix.diagonal_apply_eq]
  · have h0 : (fun y => gD d y b n) = fun _ => (0 : ℝ) := by
      funext y; simp [gD, Matrix.diagonal_apply, h]
    rw [h0, if_neg h]
    exact pd_const 0 x m

/-- δ as a real number. -/
noncomputable def δ (a b : Fin 4) : ℝ := if a = b then 1 else 0

/-- The Christoffel symbols of a diagonal metric, from the entries and their partials D. -/
noncomputable def Gd (d : X4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → X4 → ℝ) (y : X4) (a m n : Fin 4) : ℝ :=
  (1 / 2) * (d y a)⁻¹ * (δ a n * D m a y + δ m a * D n a y - δ m n * D a m y)

theorem Γ_gD (d : X4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → X4 → ℝ) {x : X4} (hne : ∀ i, d x i ≠ 0)
    (hD : ∀ μ i, pd (fun z => d z i) μ x = D μ i x) (a m n : Fin 4) :
    Γ (gD d) x a m n = Gd d D x a m n := by
  have e1 : (if a = n then pd (fun y => d y a) m x else 0) = δ a n * D m a x := by
    by_cases h : a = n <;> simp [δ, h, hD]
  have e2 : (if m = a then pd (fun y => d y m) n x else 0) = δ m a * D n a x := by
    by_cases h : m = a
    · subst h; simp [δ, hD]
    · simp [δ, h]
  have e3 : (if m = n then pd (fun y => d y m) a x else 0) = δ m n * D a m x := by
    by_cases h : m = n <;> simp [δ, h, hD]
  unfold Γ Gd
  rw [ginv_gD d hne]
  simp only [Matrix.diagonal_apply, pd_entry]
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl, e1, e2, e3]; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-! ### The Riemann tensor of a diagonal metric -/

/-- The partial derivative ∂_μ of Γ^a_{mn} at x, from d, D and the second partials DD. -/
noncomputable def GdD (d : X4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → X4 → ℝ) (DD : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : X4) (μ a m n : Fin 4) : ℝ :=
  (1 / 2) * ((d x a)⁻¹ * (δ a n * DD μ m a + δ m a * DD μ n a - δ m n * DD μ a m) +
    (δ a n * D m a x + δ m a * D n a x - δ m n * D a m x) * (-(D μ a x) / d x a ^ 2))

/-- The closed form of R^ρ_{σμν}. -/
noncomputable def RiemF (d : X4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → X4 → ℝ) (DD : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : X4) (ρ σ μ ν : Fin 4) : ℝ :=
  GdD d D DD x μ ρ ν σ - GdD d D DD x ν ρ μ σ +
    ∑ l, (Gd d D x ρ μ l * Gd d D x l ν σ - Gd d D x ρ ν l * Gd d D x l μ σ)

set_option maxHeartbeats 1000000 in
theorem Riem_gD (d : X4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → X4 → ℝ) (DD : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (U : Set X4) (hU : IsOpen U) (x : X4) (hx : x ∈ U)
    (hne : ∀ y ∈ U, ∀ i, d y i ≠ 0)
    (hD : ∀ y ∈ U, ∀ μ i, pd (fun z => d z i) μ y = D μ i y)
    (hd : ∀ i, DifferentiableAt ℝ (fun z => d z i) x)
    (hDd : ∀ μ i, DifferentiableAt ℝ (D μ i) x)
    (hDD : ∀ ν μ i, pd (D μ i) ν x = DD ν μ i) (ρ σ μ ν : Fin 4) :
    Riem (gD d) x ρ σ μ ν = RiemF d D DD x ρ σ μ ν := by
  -- Γ agrees with Gd near x
  have hev : ∀ a m n, (fun y => Γ (gD d) y a m n) =ᶠ[𝓝 x] (fun y => Gd d D y a m n) := by
    intro a m n
    filter_upwards [hU.mem_nhds hx] with y hy
    exact Γ_gD d D (hne y hy) (hD y hy) a m n
  -- the partial of Gd at x
  have hpd : ∀ κ a m n, pd (fun y => Γ (gD d) y a m n) κ x = GdD d D DD x κ a m n := by
    intro κ a m n
    have h1 : pd (fun y => Γ (gD d) y a m n) κ x = pd (fun y => Gd d D y a m n) κ x := by
      unfold pd; rw [(hev a m n).fderiv_eq]
    rw [h1]
    have hinv : DifferentiableAt ℝ (fun y => (d y a)⁻¹) x := (hd a).inv (hne x hx a)
    have h1' : DifferentiableAt ℝ (fun y => δ a n * D m a y) x := (hDd m a).const_mul _
    have h2' : DifferentiableAt ℝ (fun y => δ m a * D n a y) x := (hDd n a).const_mul _
    have h3' : DifferentiableAt ℝ (fun y => δ m n * D a m y) x := (hDd a m).const_mul _
    have h12 : DifferentiableAt ℝ (fun y => δ a n * D m a y + δ m a * D n a y) x := h1'.add h2'
    have hE : DifferentiableAt ℝ (fun y => δ a n * D m a y + δ m a * D n a y - δ m n * D a m y) x :=
      h12.sub h3'
    have hprod : DifferentiableAt ℝ (fun y => (d y a)⁻¹ *
        (δ a n * D m a y + δ m a * D n a y - δ m n * D a m y)) x := hinv.mul hE
    have hfun : (fun y => Gd d D y a m n) = fun y => (1 / 2) * ((d y a)⁻¹ *
        (δ a n * D m a y + δ m a * D n a y - δ m n * D a m y)) := by
      funext y; unfold Gd; ring
    rw [hfun, pd_const_mul _ hprod, pd_mul hinv hE, pd_inv (hd a) (hne x hx a),
      pd_sub h12 h3', pd_add h1' h2',
      pd_const_mul _ (hDd m a), pd_const_mul _ (hDd n a), pd_const_mul _ (hDd a m),
      hDD, hDD, hDD, hD x hx]
    unfold GdD
    ring
  have hG : ∀ a m n, Γ (gD d) x a m n = Gd d D x a m n := Γ_gD d D (hne x hx) (hD x hx)
  have e : Riem (gD d) x ρ σ μ ν = pd (fun y => Γ (gD d) y ρ ν σ) μ x - pd (fun y => Γ (gD d) y ρ μ σ) ν x +
      ∑ l, (Γ (gD d) x ρ μ l * Γ (gD d) x l ν σ - Γ (gD d) x ρ ν l * Γ (gD d) x l μ σ) := rfl
  rw [e, hpd μ ρ ν σ, hpd ν ρ μ σ]
  simp only [hG]
  rfl

/-! ### Product-form entries -/

/-- Entries d y i = Aᵢ(y₀)Bᵢ(y₁)Cᵢ(y₂). -/
noncomputable def dP (A B C : Fin 4 → ℝ → ℝ) : X4 → Fin 4 → ℝ :=
  fun y i => A i (y 0) * B i (y 1) * C i (y 2)

/-- Their first partials. -/
noncomputable def DP (A B C A1 B1 C1 : Fin 4 → ℝ → ℝ) : Fin 4 → Fin 4 → X4 → ℝ :=
  fun μ i y => p3 (A i (y 0)) (B i (y 1)) (C i (y 2)) (A1 i (y 0)) (B1 i (y 1)) (C1 i (y 2)) μ

/-- The factor functions of the μ-th partial. -/
noncomputable def fA (A A1 : Fin 4 → ℝ → ℝ) (μ : Fin 4) : Fin 4 → ℝ → ℝ :=
  if μ = 0 then A1 else if μ = 3 then fun _ _ => 0 else A
noncomputable def fB (B B1 : Fin 4 → ℝ → ℝ) (μ : Fin 4) : Fin 4 → ℝ → ℝ :=
  if μ = 1 then B1 else B
noncomputable def fC (C C1 : Fin 4 → ℝ → ℝ) (μ : Fin 4) : Fin 4 → ℝ → ℝ :=
  if μ = 2 then C1 else C

theorem DP_eq (A B C A1 B1 C1 : Fin 4 → ℝ → ℝ) (μ i : Fin 4) :
    DP A B C A1 B1 C1 μ i = fun y => fA A A1 μ i (y 0) * fB B B1 μ i (y 1) * fC C C1 μ i (y 2) := by
  funext y
  fin_cases μ <;> simp [DP, p3, fA, fB, fC]

/-- Second partials at x. -/
noncomputable def DDP (A B C A1 B1 C1 A2 B2 C2 : Fin 4 → ℝ → ℝ) (x : X4) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun ν μ i => p3 (fA A A1 μ i (x 0)) (fB B B1 μ i (x 1)) (fC C C1 μ i (x 2))
    (fA A1 A2 μ i (x 0) * (if μ = 3 then 0 else 1)) (fB B1 B2 μ i (x 1)) (fC C1 C2 μ i (x 2)) ν

/-- The Riemann tensor of a product-form diagonal metric at x, in closed form. The hypotheses:
the entries are nonzero on an open U ∋ x; A, B, C have the derivatives A1, B1, C1 at the
coordinates of every point of U; A1, B1, C1 have the derivatives A2, B2, C2 at x. -/
theorem Riem_prod (A B C A1 B1 C1 A2 B2 C2 : Fin 4 → ℝ → ℝ) (U : Set X4) (hU : IsOpen U)
    (x : X4) (hx : x ∈ U) (hne : ∀ y ∈ U, ∀ i, dP A B C y i ≠ 0)
    (hA : ∀ y ∈ U, ∀ i, HasDerivAt (A i) (A1 i (y 0)) (y 0))
    (hB : ∀ y ∈ U, ∀ i, HasDerivAt (B i) (B1 i (y 1)) (y 1))
    (hC : ∀ y ∈ U, ∀ i, HasDerivAt (C i) (C1 i (y 2)) (y 2))
    (hA1 : ∀ i, HasDerivAt (A1 i) (A2 i (x 0)) (x 0))
    (hB1 : ∀ i, HasDerivAt (B1 i) (B2 i (x 1)) (x 1))
    (hC1 : ∀ i, HasDerivAt (C1 i) (C2 i (x 2)) (x 2)) (ρ σ μ ν : Fin 4) :
    Riem (gD (dP A B C)) x ρ σ μ ν =
      RiemF (dP A B C) (DP A B C A1 B1 C1) (DDP A B C A1 B1 C1 A2 B2 C2 x) x ρ σ μ ν := by
  -- derivatives of the factors of the μ-th partial at x
  have hfA : ∀ μ i, HasDerivAt (fA A A1 μ i) (fA A1 A2 μ i (x 0) * (if μ = 3 then 0 else 1)) (x 0) := by
    intro μ i
    fin_cases μ
    · simpa [fA] using hA1 i
    · simpa [fA] using hA x hx i
    · simpa [fA] using hA x hx i
    · simp [fA]; exact hasDerivAt_const _ _
  have hfB : ∀ μ i, HasDerivAt (fB B B1 μ i) (fB B1 B2 μ i (x 1)) (x 1) := by
    intro μ i
    fin_cases μ
    · simpa [fB] using hB x hx i
    · simpa [fB] using hB1 i
    · simpa [fB] using hB x hx i
    · simpa [fB] using hB x hx i
  have hfC : ∀ μ i, HasDerivAt (fC C C1 μ i) (fC C1 C2 μ i (x 2)) (x 2) := by
    intro μ i
    fin_cases μ
    · simpa [fC] using hC x hx i
    · simpa [fC] using hC x hx i
    · simpa [fC] using hC1 i
    · simpa [fC] using hC x hx i
  apply Riem_gD (dP A B C) (DP A B C A1 B1 C1) (DDP A B C A1 B1 C1 A2 B2 C2 x) U hU x hx hne
  · intro y hy μ i
    exact pd_prod3 (hA y hy i) (hB y hy i) (hC y hy i) μ
  · intro i
    exact (hasFDerivAt_prod3 (hA x hx i) (hB x hx i) (hC x hx i)).differentiableAt
  · intro μ i
    rw [DP_eq]
    exact (hasFDerivAt_prod3 (hfA μ i) (hfB μ i) (hfC μ i)).differentiableAt
  · intro ν μ i
    rw [DP_eq, pd_prod3 (hfA μ i) (hfB μ i) (hfC μ i)]
    rfl

/-- The Christoffel symbols of a product-form diagonal metric at a point where the entries are
nonzero and A, B, C are differentiable. -/
theorem Γ_prod (A B C A1 B1 C1 : Fin 4 → ℝ → ℝ) (x : X4) (hne : ∀ i, dP A B C x i ≠ 0)
    (hA : ∀ i, HasDerivAt (A i) (A1 i (x 0)) (x 0)) (hB : ∀ i, HasDerivAt (B i) (B1 i (x 1)) (x 1))
    (hC : ∀ i, HasDerivAt (C i) (C1 i (x 2)) (x 2)) (a m n : Fin 4) :
    Γ (gD (dP A B C)) x a m n = Gd (dP A B C) (DP A B C A1 B1 C1) x a m n :=
  Γ_gD (dP A B C) (DP A B C A1 B1 C1) hne (fun μ i => pd_prod3 (hA i) (hB i) (hC i) μ) a m n

/-- R_{abcd} = g_{ae}R^e_{bcd} for a diagonal metric. -/
theorem RiemLow_gD (d : X4 → Fin 4 → ℝ) (x : X4) (a b c e : Fin 4) :
    RiemLow (gD d) x a b c e = d x a * Riem (gD d) x a b c e := by
  unfold RiemLow
  rw [Finset.sum_eq_single a]
  · simp [gD]
  · intro b' _ hb; simp [gD, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

/-- The Kretschmann scalar of a diagonal metric: Σ_{abce} R^a_{bce}² d_a/(d_b d_c d_e). -/
theorem kretschmann_gD (d : X4 → Fin 4 → ℝ) (x : X4) (hne : ∀ i, d x i ≠ 0) :
    kretschmann (gD d) x = ∑ a, ∑ b, ∑ c, ∑ e,
      Riem (gD d) x a b c e ^ 2 * d x a / (d x b * d x c * d x e) := by
  unfold kretschmann
  rw [ginv_gD d hne]
  simp only [RiemLow_gD, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun e _ => ?_))))
  have := hne a; have := hne b; have := hne c; have := hne e
  field_simp

/-- R_{μν} = Σ_a R^a_{μaν}. -/
theorem Ric_eq (g : X4 → Matrix (Fin 4) (Fin 4) ℝ) (x : X4) (μ ν : Fin 4) :
    Ric g x μ ν = ∑ a, Riem g x a μ a ν := rfl

/-- The scalar curvature of a diagonal metric: Σ_μ R_{μμ}/d_μ. -/
theorem scal_gD (d : X4 → Fin 4 → ℝ) (x : X4) (hne : ∀ i, d x i ≠ 0) :
    scal (gD d) x = ∑ μ, (d x μ)⁻¹ * Ric (gD d) x μ μ := by
  unfold scal
  rw [ginv_gD d hne]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [Finset.sum_eq_single μ]
  · simp
  · intro b _ hb; simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

end GUT.Curv

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.Curv.pd_of_hasFDerivAt
#print axioms GUT.Curv.prj_apply
#print axioms GUT.Curv.hasFDerivAt_prod3
#print axioms GUT.Curv.pd_prod3
#print axioms GUT.Curv.pd_add
#print axioms GUT.Curv.pd_sub
#print axioms GUT.Curv.pd_mul
#print axioms GUT.Curv.pd_const_mul
#print axioms GUT.Curv.pd_inv
#print axioms GUT.Curv.pd_const
#print axioms GUT.Curv.ginv_gD
#print axioms GUT.Curv.pd_entry
#print axioms GUT.Curv.Γ_gD
#print axioms GUT.Curv.Riem_gD
#print axioms GUT.Curv.DP_eq
#print axioms GUT.Curv.Riem_prod
#print axioms GUT.Curv.Γ_prod
#print axioms GUT.Curv.RiemLow_gD
#print axioms GUT.Curv.kretschmann_gD
#print axioms GUT.Curv.Ric_eq
#print axioms GUT.Curv.scal_gD
-- end of axiom audit
