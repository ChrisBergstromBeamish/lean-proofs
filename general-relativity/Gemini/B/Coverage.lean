import Gemini.A.Defs
import Gemini.B.Data

/-!
# Gemini · B · Coverage (contract D.10): Appendix F

Agent B, prompt 2 (GEM-2B). Certified module: no `sorry`, no `admit`, no `axiom`, no
trust-expanding step; every theorem ends with `#print axioms`.

Source: `lean_package/source_markdown/Appendix F_ Frame-Correct Superposition and Entangled-State
Coverage.txt` (not edited by EDIT-1).

The author's setup on the collapse (his words, HINT, 28 November 2026; a ruling ID was not
supplied), stated before AF §§8, 13 and 15: "A record isn't anything. It's just an observation that
collapses the wave function" and "Yes, and remember that our premise that it collapses everywhere
at once and separately in each internal dimension". In AF the C1 event (40), (II.22) updates the
complete joint coefficient array at one time τ* and conserves the complete charges. Whether one slot
index of AF's spin-doublet carrier stands for one of the author's internal spaces is not stated in
the package and is not yet understood here; nothing below depends on it.

AF's roots are not in the package (contract A.5 item 14). Every displayed root formula enters as a
hypothesis or a definition named after its premise (P-AF-SCCOV, P-AF-OVL, P-AF-C1, P-AF-FC1,
P-AF-J13, P-AF-FG1, P-AF-HIST; all UNTRACED, L2). The roots AF does not display (C-PHASE's
measure, FG1's δH_on/δe = N and (II.16)) leave their claims C-MD (no declaration). No Einstein
equation, no retarded propagation and no GR regularity condition enters any statement (AF L943,
AF E8).

The finite-mode objects are coefficient arrays over a finite index type; a joint array of n binary
slots is a function (Fin n → Fin 2) → ℂ. The word "record" is AF's; it is kept only inside
quotation marks, as the author's words direct.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Real Filter Topology MeasureTheory Set Matrix

namespace GUT.Coverage

/-- ⟨c₁, c₂⟩ = Σ_a conj(c₁ a) c₂ a. -/
noncomputable def ip {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ℂ) : ℂ :=
  ∑ a, (starRingEnd ℂ) (c₁ a) * c₂ a
/-- H_w(b) = b†Kb (AF (11)). -/
noncomputable def Hw {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b : Fin m → ℂ) : ℂ := ip b (K *ᵥ b)

/-! ## Helpers (mathematics, not claims) -/

section ipLemmas
variable {ι : Type*} [Fintype ι]

theorem ip_add_left (x y z : ι → ℂ) : ip (x + y) z = ip x z + ip y z := by
  simp [ip, add_mul, Finset.sum_add_distrib]
theorem ip_add_right (x y z : ι → ℂ) : ip x (y + z) = ip x y + ip x z := by
  simp [ip, mul_add, Finset.sum_add_distrib]
theorem ip_sub_right (x y z : ι → ℂ) : ip x (y - z) = ip x y - ip x z := by
  simp [ip, mul_sub, Finset.sum_sub_distrib]
theorem ip_smul_left (c : ℂ) (x y : ι → ℂ) : ip (c • x) y = (starRingEnd ℂ) c * ip x y := by
  simp [ip, Finset.mul_sum, mul_assoc]
theorem ip_smul_right (c : ℂ) (x y : ι → ℂ) : ip x (c • y) = c * ip x y := by
  simp [ip, Finset.mul_sum, mul_left_comm]
theorem ip_zero_right (x : ι → ℂ) : ip x 0 = 0 := by simp [ip]
theorem ip_neg_right (x y : ι → ℂ) : ip x (-y) = -ip x y := by simp [ip, Finset.sum_neg_distrib]
theorem ip_self (x : ι → ℂ) : ip x x = ((∑ a, Complex.normSq (x a) : ℝ) : ℂ) := by
  simp only [ip, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, Complex.mul_conj]
theorem ip_single_left [DecidableEq ι] (a : ι) (w : ι → ℂ) : ip (Pi.single a 1) w = w a := by
  simp [ip, Pi.single_apply]
theorem ip_single_single [DecidableEq ι] (a b : ι) :
    ip (Pi.single a (1 : ℂ)) (Pi.single b 1) = if a = b then 1 else 0 := by
  rw [ip_single_left]; simp [Pi.single_apply, eq_comm]

end ipLemmas

theorem ip_herm {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) (b₁ b₂ : Fin m → ℂ) :
    ip b₂ (K *ᵥ b₁) = (starRingEnd ℂ) (ip b₁ (K *ᵥ b₂)) := by
  simp only [ip, Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  have h := hK.apply a c
  rw [← h]
  simp only [RCLike.star_def, Complex.conj_conj]
  ring

theorem Hw_line {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b v : Fin m → ℂ) (t : ℝ) :
    Hw K (b + (t : ℂ) • v) =
      Hw K b + (t : ℂ) * (ip v (K *ᵥ b) + ip b (K *ᵥ v)) + (t : ℂ) ^ 2 * ip v (K *ᵥ v) := by
  simp only [Hw, Matrix.mulVec_add, Matrix.mulVec_smul, ip_add_left, ip_add_right, ip_smul_left,
    ip_smul_right, Complex.conj_ofReal]
  ring

theorem deriv_Hw_line {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b v : Fin m → ℂ) :
    deriv (fun t : ℝ => Hw K (b + (t : ℂ) • v)) 0 = ip v (K *ᵥ b) + ip b (K *ᵥ v) := by
  have hfun : (fun t : ℝ => Hw K (b + (t : ℂ) • v)) = fun t : ℝ =>
      (fun w : ℂ => Hw K b + w * (ip v (K *ᵥ b) + ip b (K *ᵥ v)) + w ^ 2 * ip v (K *ᵥ v)) (t : ℂ) :=
    funext (Hw_line K b v)
  rw [hfun]
  have hd : HasDerivAt (fun w : ℂ => Hw K b + w * (ip v (K *ᵥ b) + ip b (K *ᵥ v)) +
      w ^ 2 * ip v (K *ᵥ v))
      (1 * (ip v (K *ᵥ b) + ip b (K *ᵥ v)) + ((2 : ℕ) * ((0 : ℝ) : ℂ) ^ (2 - 1) * 1) *
        ip v (K *ᵥ v)) ((0 : ℝ) : ℂ) := by
    refine ((hasDerivAt_id _).mul_const _ |>.const_add _).add ?_
    exact ((hasDerivAt_id _).pow 2).mul_const _
  rw [(hd.comp_ofReal).deriv]
  simp

/-! ## Class A -/

/-- AF-2-2 (AF L63, L218), class A, for any ℂ-linear operator: if both waves solve the
homogeneous equation, so does every combination (AF_2_1 makes L_{f,h,A} one on the C² class). -/
theorem AF_2_2 {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (L : V →ₗ[ℂ] W) (ψ₁ ψ₂ : V) (h₁ : L ψ₁ = 0) (h₂ : L ψ₂ = 0) (α β : ℂ) :
    L (α • ψ₁ + β • ψ₂) = 0 := by
  rw [map_add, map_smul, map_smul, h₁, h₂, smul_zero, smul_zero, add_zero]

/-- AF-4-1 (AF L136–148), class A: the Wirtinger derivative of H_w = b†Kb with respect to b̄_a,
(1/2)(∂/∂x + i∂/∂y) along b_a = x + iy, is (Kb)_a (AF (12)); it is linear in b. -/
theorem AF_4_1 {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b : Fin m → ℂ) (a : Fin m) :
    (1 / 2 : ℂ) * (deriv (fun t : ℝ => Hw K (b + (t : ℂ) • Pi.single a 1)) 0 +
      Complex.I * deriv (fun t : ℝ => Hw K (b + (t : ℂ) • Pi.single a Complex.I)) 0) = (K *ᵥ b) a := by
  rw [deriv_Hw_line, deriv_Hw_line]
  have hI : (Pi.single a Complex.I : Fin m → ℂ) = Complex.I • Pi.single a 1 := by
    ext i; simp [Pi.single_apply]
  rw [hI, Matrix.mulVec_smul, ip_smul_left, ip_smul_right, ip_single_left, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- AF-4-3 (AF L161–168), class A: AF (15) for Hermitian K. -/
theorem AF_4_3 {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) (α β : ℂ) (b₁ b₂ : Fin m → ℂ) :
    (Hw K (α • b₁ + β • b₂)).re = Complex.normSq α * (Hw K b₁).re + Complex.normSq β * (Hw K b₂).re
      + 2 * ((starRingEnd ℂ) α * β * ip b₁ (K *ᵥ b₂)).re := by
  have hexp : Hw K (α • b₁ + β • b₂) = (starRingEnd ℂ) α * α * Hw K b₁ +
      (starRingEnd ℂ) α * β * ip b₁ (K *ᵥ b₂) + (starRingEnd ℂ) β * α * ip b₂ (K *ᵥ b₁) +
      (starRingEnd ℂ) β * β * Hw K b₂ := by
    simp only [Hw, Matrix.mulVec_add, Matrix.mulVec_smul, ip_add_left, ip_add_right, ip_smul_left,
      ip_smul_right]
    ring
  rw [hexp, ip_herm K hK b₁ b₂]
  have h1 : (starRingEnd ℂ) β * α * (starRingEnd ℂ) (ip b₁ (K *ᵥ b₂)) =
      (starRingEnd ℂ) ((starRingEnd ℂ) α * β * ip b₁ (K *ᵥ b₂)) := by
    rw [map_mul, map_mul, Complex.conj_conj]; ring
  rw [h1]
  have hα : (starRingEnd ℂ) α * α = (Complex.normSq α : ℂ) := by rw [mul_comm, Complex.mul_conj]
  have hβ : (starRingEnd ℂ) β * β = (Complex.normSq β : ℂ) := by rw [mul_comm, Complex.mul_conj]
  rw [hα, hβ]
  simp only [Complex.add_re, Complex.conj_re, Complex.re_ofReal_mul]
  ring

/-- AF-4-4 (AF L171–183), class A: AF (17) under P-AF-FC1 (F_R[b] = εb†E'(X_R)b, E' Hermitian). -/
theorem AF_4_4 {m : ℕ} (E' : Matrix (Fin m) (Fin m) ℂ) (hE : E'.IsHermitian) (ε : ℝ) (α β : ℂ)
    (b₁ b₂ : Fin m → ℂ) :
    ε * (Hw E' (α • b₁ + β • b₂)).re = Complex.normSq α * (ε * (Hw E' b₁).re)
      + Complex.normSq β * (ε * (Hw E' b₂).re) + 2 * ε * ((starRingEnd ℂ) α * β * ip b₁ (E' *ᵥ b₂)).re := by
  rw [AF_4_3 E' hE α β b₁ b₂]; ring

/-- AF-5-1 (AF L184–206), class A: AF (20) for every coefficient array (P-AF-J13); nothing uses
factorization. -/
theorem AF_5_1 {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ} (Ξ : Fin m → V) (Kl : V →ₗ[ℂ] V)
    (Km : Matrix (Fin m) (Fin m) ℂ) (hK : ∀ a, Kl (Ξ a) = ∑ d, Km d a • Ξ d) (c : Fin m → ℂ) :
    Kl (∑ a, c a • Ξ a) = ∑ d, (∑ a, Km d a * c a) • Ξ d := by
  simp only [map_sum, map_smul, hK, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]

/-- AF-5-1, second part, class A: a linear joint action can map a product array to a non-product
array ("A general linear joint interaction can mix product basis states and produce
entanglement"). -/
theorem AF_5_1_entangling : ∃ (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (u v : Fin 2 → ℂ),
    ¬ ∃ u' v' : Fin 2 → ℂ, ∀ i j, (K *ᵥ fun p => u p.1 * v p.2) (i, j) = u' i * v' j := by
  refine ⟨Matrix.of fun p q => if q = (0, 0) ∧ (p = (0, 0) ∨ p = (1, 1)) then 1 else 0,
    ![1, 0], ![1, 0], ?_⟩
  rintro ⟨u', v', h⟩
  have h00 := h 0 0
  have h11 := h 1 1
  have h01 := h 0 1
  have h10 := h 1 0
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h00 h11 h01 h10
  have key : (u' 0 * v' 0) * (u' 1 * v' 1) = (u' 0 * v' 1) * (u' 1 * v' 0) := by ring
  rw [← h00, ← h11] at key
  rcases h01 with h01 | h01 <;> simp [h01] at key

/-- The Gaussian form factor of (II.29). -/
noncomputable def pσ (σ : ℝ) (x : E3) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) / (2 * π * σ ^ 2) ^ ((3 : ℝ) / 2)
/-- The FG1 source (31) for composites A with E_A, X_A, P_A (P-AF-FG1). -/
noncomputable def eSrc {nA : ℕ} (cl σ : ℝ) (E : Fin nA → ℝ) (X P : Fin nA → E3) (x : E3) : ℝ :=
  ∑ A, Real.sqrt (E A ^ 2 + cl ^ 2 * ‖P A‖ ^ 2) * pσ σ (x - X A)

/-- AF-7-3 (AF L317–320), second part, class A: two different sources can have equal totals
("This condition is stronger than conserving the sum of energies"): a displaced Gaussian. -/
theorem AF_7_3_totals (σ : ℝ) (hσ : 0 < σ) (X : E3) (hX : X ≠ 0) :
    pσ σ ≠ (fun x => pσ σ (x - X)) ∧ ∫ x, pσ σ x = ∫ x, pσ σ (x - X) := by
  refine ⟨?_, (integral_sub_right_eq_self (fun x => pσ σ x) X).symm⟩
  intro h
  have h0 := congrFun h 0
  have hden : 0 < (2 * π * σ ^ 2) ^ ((3 : ℝ) / 2) := by positivity
  simp only [pσ, norm_zero, zero_sub, norm_neg] at h0
  rw [div_left_inj₀ hden.ne'] at h0
  have h1 : Real.exp (-‖X‖ ^ 2 / (2 * σ ^ 2)) = 1 := by
    rw [← h0]; simp
  rw [Real.exp_eq_one_iff] at h1
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have : ‖X‖ ^ 2 = 0 := by
    have := div_eq_zero_iff.mp h1
    rcases this with h | h
    · linarith [neg_eq_zero.mp h]
    · linarith
  exact hX (norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this))

/-- Helper: ⟨xe_a + ye_b, M(xe_a + ye_b)⟩ for a ≠ b. -/
theorem ip_two {m : ℕ} (Em : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) (hab : a ≠ b) (x y : ℂ) :
    ip (x • Pi.single a 1 + y • Pi.single b 1) (x • Pi.single a 1 + y • Pi.single b 1) =
        (starRingEnd ℂ) x * x + (starRingEnd ℂ) y * y ∧
      ip (x • Pi.single a 1 + y • Pi.single b 1) (Em *ᵥ (x • Pi.single a 1 + y • Pi.single b 1)) =
        (starRingEnd ℂ) x * x * Em a a + (starRingEnd ℂ) x * y * Em a b +
          (starRingEnd ℂ) y * x * Em b a + (starRingEnd ℂ) y * y * Em b b := by
  have hs : ∀ i j : Fin m, ip (Pi.single i (1 : ℂ)) (Em *ᵥ Pi.single j 1) = Em i j := by
    intro i j; rw [ip_single_left, Matrix.mulVec_single_one]; simp [Matrix.transpose_apply]
  constructor
  · simp [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_single_single, hab,
      Ne.symm hab]
    ring
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ip_add_left, ip_add_right, ip_smul_left,
      ip_smul_right, hs]
    ring

/-- AF-7-4 (AF L321–340), class A: every normalized superposition has the same energy E₀ exactly
when E_mat = E₀I (AF (36)); "a verification condition derived here, not a newly imposed law". -/
theorem AF_7_4 {m : ℕ} (Em : Matrix (Fin m) (Fin m) ℂ) (hE : Em.IsHermitian) (E₀ : ℝ) :
    (∀ c : Fin m → ℂ, ip c c = 1 → ip c (Em *ᵥ c) = E₀) ↔ Em = (E₀ : ℂ) • 1 := by
  constructor
  · intro H
    have hdiag : ∀ a, Em a a = E₀ := by
      intro a
      have h1 := H (Pi.single a 1) (by rw [ip_single_single]; simp)
      rw [ip_single_left, Matrix.mulVec_single_one] at h1
      simpa [Matrix.transpose_apply] using h1
    ext a b
    by_cases hab : a = b
    · subst hab; simp [hdiag]
    · have hn1 := (ip_two Em a b hab ((3 / 5 : ℝ) : ℂ) ((4 / 5 : ℝ) : ℂ)).1
      have he1 := (ip_two Em a b hab ((3 / 5 : ℝ) : ℂ) ((4 / 5 : ℝ) : ℂ)).2
      have hn2 := (ip_two Em a b hab ((3 / 5 : ℝ) : ℂ) (Complex.I * ((4 / 5 : ℝ) : ℂ))).1
      have he2 := (ip_two Em a b hab ((3 / 5 : ℝ) : ℂ) (Complex.I * ((4 / 5 : ℝ) : ℂ))).2
      simp only [Complex.conj_ofReal, map_mul, Complex.conj_I] at hn1 he1 hn2 he2
      have n1 : ((3 / 5 : ℝ) : ℂ) * ((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * ((4 / 5 : ℝ) : ℂ) = 1 := by
        push_cast; norm_num
      have n2 : ((3 / 5 : ℝ) : ℂ) * ((3 / 5 : ℝ) : ℂ) +
          -Complex.I * ((4 / 5 : ℝ) : ℂ) * (Complex.I * ((4 / 5 : ℝ) : ℂ)) = 1 := by
        push_cast; ring_nf; rw [Complex.I_sq]; norm_num
      have e1 := H _ (hn1.trans n1)
      have e2 := H _ (hn2.trans n2)
      rw [he1, hdiag a, hdiag b] at e1
      rw [he2, hdiag a, hdiag b] at e2
      have k1 : Em a b + Em b a = 0 := by
        push_cast at e1
        linear_combination (25 / 12 : ℂ) * e1
      have k2 : Em a b - Em b a = 0 := by
        push_cast at e2
        ring_nf at e2
        rw [Complex.I_sq] at e2
        have : Complex.I * (Em a b - Em b a) = 0 := by linear_combination (25 / 12 : ℂ) * e2
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h Complex.I_ne_zero
        · exact h
      have : Em a b = 0 := by linear_combination (1 / 2 : ℂ) * k1 + (1 / 2 : ℂ) * k2
      simp [this, hab]
  · rintro rfl c hc
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, ip_smul_right, hc, mul_one]

/-- AF-7-4, second part, class A: equal diagonal energies alone do not suffice. -/
theorem AF_7_4_diag : ∃ Em : Matrix (Fin 2) (Fin 2) ℂ, Em.IsHermitian ∧ Em 0 0 = Em 1 1 ∧
    ∃ c : Fin 2 → ℂ, ip c c = 1 ∧ ip c (Em *ᵥ c) ≠ Em 0 0 := by
  refine ⟨!![0, 1; 1, 0], ?_, by simp, ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [ip, Fin.sum_univ_two, Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    push_cast; norm_num
  · simp only [ip, Fin.sum_univ_two, Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; norm_num

/-- AF-7-5 (AF L341–351), class A: AF (37) for any linear Δ with Δ1 = 0 (P-AF-FG1). -/
theorem AF_7_5 (κ : ℝ) (Δ : (E3 → ℝ) →ₗ[ℝ] (E3 → ℝ)) (h1 : Δ (fun _ => 1) = 0) (eA eB uA uB : E3 → ℝ)
    (hA : Δ uA = fun x => 2 * π * κ * eA x * uA x) (hB : Δ uB = fun x => 2 * π * κ * eB x * uB x) (x : E3) :
    Δ (uA + uB - fun _ => 1) x - 2 * π * κ * (eA x + eB x) * (uA x + uB x - 1)
      = 2 * π * κ * (eA x * (1 - uB x) + eB x * (1 - uA x)) := by
  rw [map_sub, map_add, h1, hA, hB]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  ring

/-- AF-7-7 (AF L354–369), class A: AF (38), the remainder w = u_{A+B} − v solves the displayed
equation and w → 0. -/
theorem AF_7_7 (κ : ℝ) (Δ : (E3 → ℝ) →ₗ[ℝ] (E3 → ℝ)) (h1 : Δ (fun _ => 1) = 0) (eA eB uA uB uAB : E3 → ℝ)
    (hA : Δ uA = fun x => 2 * π * κ * eA x * uA x) (hB : Δ uB = fun x => 2 * π * κ * eB x * uB x)
    (hAB : Δ uAB = fun x => 2 * π * κ * (eA x + eB x) * uAB x)
    (hinf : Tendsto uA (cocompact E3) (𝓝 1) ∧ Tendsto uB (cocompact E3) (𝓝 1) ∧
      Tendsto uAB (cocompact E3) (𝓝 1)) :
    (∀ x, Δ (uAB - (uA + uB - fun _ => 1)) x - 2 * π * κ * (eA x + eB x) * (uAB x - (uA x + uB x - 1))
      = -(2 * π * κ * (eA x * (1 - uB x) + eB x * (1 - uA x)))) ∧
      Tendsto (fun x => uAB x - (uA x + uB x - 1)) (cocompact E3) (𝓝 0) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [map_sub, map_sub, map_add, h1, hA, hB, hAB]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    ring
  · have := hinf.2.2.sub ((hinf.1.add hinf.2.1).sub_const 1)
    simpa using this

/-- AF-7-7, Eq. (39), class A: the residual of a superposition in a third geometry g*. -/
theorem AF_7_7_eq39 {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (Ls L₁ L₂ : V →ₗ[ℂ] W) (ψ₁ ψ₂ : V) (h₁ : L₁ ψ₁ = 0) (h₂ : L₂ ψ₂ = 0) (α β : ℂ) :
    Ls (α • ψ₁ + β • ψ₂) = α • (Ls - L₁) ψ₁ + β • (Ls - L₂) ψ₂ := by
  simp [LinearMap.sub_apply, h₁, h₂]

/-- AF-8-1 (AF L370–377), class A: AF (40), C1's joint selection preserves normalization, zero
support and every complex ratio inside the class, and needs no product state (P-AF-C1; the author's
setup on the collapse is stated in the module header). -/
theorem AF_8_1 {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) (hc : ip c c = 1) (I : Finset ι)
    (hw : 0 < ∑ a ∈ I, Complex.normSq (c a)) :
    let w := ∑ a ∈ I, Complex.normSq (c a)
    let c' : ι → ℂ := fun a => if a ∈ I then c a / (Real.sqrt w : ℂ) else 0
    ip c' c' = 1 ∧ (∀ a, c a = 0 → c' a = 0) ∧ ∀ a ∈ I, ∀ b ∈ I, c' a * c b = c a * c' b := by
  intro w c'
  have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw.le
  refine ⟨?_, ?_, ?_⟩
  · rw [ip_self]
    have hpt : ∀ a, Complex.normSq (c' a) = if a ∈ I then Complex.normSq (c a) / w else 0 := by
      intro a
      simp only [c']
      split_ifs
      · rw [Complex.normSq_div, Complex.normSq_ofReal, hsq]
      · simp
    simp only [hpt]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hw.ne']
    simp
  · intro a ha
    simp [c', ha]
  · intro a ha b hb
    simp only [c', if_pos ha, if_pos hb]
    ring

/-- AF-8-4 (AF L389), class A: class truncation is linear; normalization by √w_λ is not (a
one-entry example: the normalized sum differs from the sum of the normalized parts). -/
theorem AF_8_4 {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    (∀ (c₁ c₂ : ι → ℂ) (α β : ℂ), (fun a => if a ∈ I then (α • c₁ + β • c₂) a else 0)
      = α • (fun a => if a ∈ I then c₁ a else 0) + β • (fun a => if a ∈ I then c₂ a else 0)) ∧
    (fun a : Fin 1 => ((1 : ℂ) + 1) / (Real.sqrt (Complex.normSq ((1 : ℂ) + 1)) : ℂ))
      ≠ (fun a : Fin 1 => (1 : ℂ) / (Real.sqrt (Complex.normSq (1 : ℂ)) : ℂ) +
        1 / (Real.sqrt (Complex.normSq (1 : ℂ)) : ℂ)) := by
  refine ⟨fun c₁ c₂ α β => ?_, ?_⟩
  · ext a; by_cases ha : a ∈ I <;> simp [ha]
  · intro h
    have h0 := congrFun h 0
    have h4 : Complex.normSq ((1 : ℂ) + 1) = 4 := by
      rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]; norm_num
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, hs4, Complex.normSq_one, Real.sqrt_one] at h0
    norm_num at h0

/-- AF-11-4 (AF L486–498), class A: the shape g(y) = (1 − y²)²(1 + 3y²) of AF's "record"
potential H_r (II.9a): g(0) = 1, g'(0) = 0, g(±1) = 0, g'(±1) = 0, g''(±1) = 32 > 0. -/
theorem AF_11_4 :
    let g : Polynomial ℝ := (1 - Polynomial.X ^ 2) ^ 2 * (1 + 3 * Polynomial.X ^ 2)
    g.eval 0 = 1 ∧ (Polynomial.derivative g).eval 0 = 0 ∧ g.eval 1 = 0 ∧ g.eval (-1) = 0 ∧
      (Polynomial.derivative g).eval 1 = 0 ∧ (Polynomial.derivative g).eval (-1) = 0 ∧
      (Polynomial.derivative (Polynomial.derivative g)).eval 1 = 32 ∧
      (Polynomial.derivative (Polynomial.derivative g)).eval (-1) = 32 := by
  intro g
  have hg : g = 1 + Polynomial.X ^ 2 - 5 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 6 := by
    simp only [g]; ring
  rw [hg]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_one, Polynomial.derivative_ofNat,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_C,
    Polynomial.derivative_C, Polynomial.eval_natCast, Polynomial.derivative_natCast,
    Polynomial.derivative_X, zero_mul, zero_add, add_zero, mul_one]
  norm_num

/-- AF-12-2 (AF L510–525), class A: (II.11)–(II.12) and Ė = 0, given (II.10) and ṅ = (L/J) × n
(P-AF-C1): d/dτ(J_w + L) = 0 (here d/dτ S₁ + d/dτ L = 0, the other slots being constant), and the
changes of E_w = qΩ − Γn·S₁ and of |L|²/(2J) cancel. -/
theorem AF_12_2 (Γc J : ℝ) (hJ : 0 < J) (nv S₁ L Ldot S₁dot ndot : Fin 3 → ℝ)
    (hS : S₁dot = -Γc • crossProduct nv S₁) (hL : Ldot = Γc • crossProduct nv S₁)
    (hn : ndot = crossProduct ((1 / J) • L) nv) :
    S₁dot + Ldot = 0 ∧ -Γc * (ndot ⬝ᵥ S₁ + nv ⬝ᵥ S₁dot) = -Γc * (ndot ⬝ᵥ S₁) ∧
      (L ⬝ᵥ Ldot) / J = Γc * (ndot ⬝ᵥ S₁) ∧ -Γc * (ndot ⬝ᵥ S₁ + nv ⬝ᵥ S₁dot) + (L ⬝ᵥ Ldot) / J = 0 := by
  subst hS hL hn
  have hJ' : J ≠ 0 := hJ.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; simp
  · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-- AF-12-6 (AF L560–577), class A: the remainder (II.18) vanishes for one common generator. -/
theorem AF_12_6 {m : ℕ} (Keff : Matrix (Fin m) (Fin m) ℂ) (α β : ℂ) (c₁ c₂ : Fin m → ℂ) :
    Keff *ᵥ (α • c₁ + β • c₂) - α • (Keff *ᵥ c₁) - β • (Keff *ᵥ c₂) = 0 := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; abel

/-- AF-12-7 (AF L579–600), class A: (II.H1)–(II.H2) under P-AF-HIST: coarsening never splits a
class, and the growth is strict exactly when a new distinction is lost. -/
theorem AF_12_7 {H ρa ρb : Type*} (Rj : H → ρa) (Cj : ρa → ρb) (hs : H) :
    {h | Rj h = Rj hs} ⊆ {h | (Cj ∘ Rj) h = (Cj ∘ Rj) hs} ∧
      ({h | Rj h = Rj hs} ⊂ {h | (Cj ∘ Rj) h = (Cj ∘ Rj) hs} ↔
        ∃ h, Rj h ≠ Rj hs ∧ Cj (Rj h) = Cj (Rj hs)) := by
  have hsub : {h | Rj h = Rj hs} ⊆ {h | (Cj ∘ Rj) h = (Cj ∘ Rj) hs} := by
    intro h hh; simp only [Set.mem_setOf_eq, Function.comp_apply] at hh ⊢; rw [hh]
  refine ⟨hsub, ?_⟩
  rw [Set.ssubset_iff_of_subset hsub]
  simp only [Set.mem_setOf_eq, Function.comp_apply]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩

/-- AF-12-9 (AF L618–624), class A: (II.H5) for finite families in ℂ. -/
theorem AF_12_9 {m : ℕ} (a A : Fin m → ℂ) :
    Complex.normSq (∑ h, a h * A h) = ∑ h, Complex.normSq (a h * A h) +
      2 * (∑ h, ∑ k, if h < k then (starRingEnd ℂ) (a h) * a k * (starRingEnd ℂ) (A h) * A k else 0).re := by
  set z : Fin m → ℂ := fun h => a h * A h with hz
  have hkey : ∀ h k, (if h < k then (starRingEnd ℂ) (a h) * a k * (starRingEnd ℂ) (A h) * A k else 0)
      = if h < k then (starRingEnd ℂ) (z h) * z k else 0 := by
    intro h k; split_ifs
    · simp only [hz, map_mul]; ring
    · rfl
  simp_rw [hkey]
  have hns : (Complex.normSq (∑ h, z h) : ℂ) = ∑ h, ∑ k, (starRingEnd ℂ) (z h) * z k := by
    rw [← Complex.mul_conj, mul_comm, map_sum, Finset.sum_mul_sum]
  have hsplit : ∀ h k, (starRingEnd ℂ) (z h) * z k =
      (if h < k then (starRingEnd ℂ) (z h) * z k else 0) +
      (if h = k then (starRingEnd ℂ) (z h) * z k else 0) +
      (if k < h then (starRingEnd ℂ) (z h) * z k else 0) := by
    intro h k
    rcases lt_trichotomy h k with hl | he | hg
    · simp [hl, hl.ne, not_lt.mpr hl.le]
    · simp [he]
    · simp [hg, hg.ne', not_lt.mpr hg.le]
  have hdiag : ∑ h, ∑ k, (if h = k then (starRingEnd ℂ) (z h) * z k else 0) =
      ∑ h, (Complex.normSq (z h) : ℂ) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [mul_comm, Complex.mul_conj]
  have hlow : ∑ h, ∑ k, (if k < h then (starRingEnd ℂ) (z h) * z k else 0) =
      ∑ h, ∑ k, (if h < k then (starRingEnd ℂ) (z k) * z h else 0) := by
    rw [Finset.sum_comm]
  have hre : (∑ h, ∑ k, (if h < k then (starRingEnd ℂ) (z k) * z h else 0)).re =
      (∑ h, ∑ k, (if h < k then (starRingEnd ℂ) (z h) * z k else 0)).re := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [show (starRingEnd ℂ) (z k) * z h = (starRingEnd ℂ) ((starRingEnd ℂ) (z h) * z k) by
        simp [map_mul, mul_comm], Complex.conj_re]
    · rfl
  have hfin : (Complex.normSq (∑ h, z h) : ℂ) =
      (∑ h, ∑ k, (if h < k then (starRingEnd ℂ) (z h) * z k else 0)) + ∑ h, (Complex.normSq (z h) : ℂ) +
      ∑ h, ∑ k, (if h < k then (starRingEnd ℂ) (z k) * z h else 0) := by
    rw [hns, ← hdiag, ← hlow]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => hsplit h k
  have := congrArg Complex.re hfin
  simp only [Complex.ofReal_re, Complex.add_re] at this
  rw [this, hre]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]
  ring

/-- AF-12-10 (AF L627–633), class A: (II.H6) pointwise, for a finite family with Σw = 1 and
Δu_h = 2πκe_hu_h (P-AF-FG1): the covariance identity. -/
theorem AF_12_10 {m : ℕ} (κ : ℝ) (w e u : Fin m → ℝ) (hw : ∑ h, w h = 1) :
    ∑ h, w h * (2 * π * κ * e h * u h) = 2 * π * κ * ((∑ h, w h * e h) * (∑ h, w h * u h) +
      ∑ h, w h * (e h - ∑ h', w h' * e h') * (u h - ∑ h', w h' * u h')) := by
  set eb := ∑ h', w h' * e h'
  set ub := ∑ h', w h' * u h'
  have hcov : ∑ h, w h * (e h - eb) * (u h - ub) = ∑ h, w h * e h * u h - eb * ub := by
    have : ∀ h, w h * (e h - eb) * (u h - ub) =
        w h * e h * u h - ub * (w h * e h) - eb * (w h * u h) + eb * ub * w h := by intro h; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
    ring
  rw [hcov]
  have : ∑ h, w h * (2 * π * κ * e h * u h) = 2 * π * κ * ∑ h, w h * e h * u h := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
  rw [this]; ring

/-- AF-13-3 (AF L672–706), class A: (II.23)–(II.26): the buffer rescaling sets B = B_σ⁺, the
change of |L|²/(2J) under L⁺ = L⁻ − ΔJ is the displayed one, the complete energy (II.9) is the same
before and after (the "record" goes from its ready point r = 0 to the written point r = σa_r, whose
potential is zero), and J_w + L is conserved (P-AF-C1: the reset and the release of E_R are C1's
rules). Superscripts: m for "−" (before), p for "+" (after). -/
theorem AF_13_3 (J Erest ER Bm Ewm Ewp Mb νb Mr ar qbm pbm σs : ℝ) (hJ : 0 < J) (hMb : 0 < Mb)
    (hνb : 0 < νb) (hMr : 0 < Mr) (har : 0 < ar) (Lm ΔJ Jwm : Fin 3 → ℝ)
    (hBm : Bm = pbm ^ 2 / (2 * Mb) + 1 / 2 * Mb * νb ^ 2 * qbm ^ 2) (hBpos : 0 < Bm) (hσ : σs = 1 ∨ σs = -1) :
    let Lp := Lm - ΔJ
    let Δσ := Ewp - Ewm - (Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J)
    let Bp := Bm + ER - Δσ
    let Hr := fun r pr : ℝ => pr ^ 2 / (2 * Mr) + ER * (1 - (r / ar) ^ 2) ^ 2 * (1 + 3 * (r / ar) ^ 2)
    (0 < Bp → (Real.sqrt (Bp / Bm) * pbm) ^ 2 / (2 * Mb) + 1 / 2 * Mb * νb ^ 2 * (Real.sqrt (Bp / Bm) * qbm) ^ 2 = Bp) ∧
      (Lp ⬝ᵥ Lp) / (2 * J) - (Lm ⬝ᵥ Lm) / (2 * J) = -(Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J) ∧
      Erest + Ewp + (Lp ⬝ᵥ Lp) / (2 * J) + Bp + Hr (σs * ar) 0
        = Erest + Ewm + (Lm ⬝ᵥ Lm) / (2 * J) + Bm + Hr 0 0 ∧
      (Jwm + ΔJ) + Lp = Jwm + Lm := by
  intro Lp Δσ Bp Hr
  have hdot : Lp ⬝ᵥ Lp = Lm ⬝ᵥ Lm - 2 * (Lm ⬝ᵥ ΔJ) + ΔJ ⬝ᵥ ΔJ := by
    simp only [Lp, sub_dotProduct, dotProduct_sub, dotProduct_comm ΔJ Lm]; ring
  have hJ' : J ≠ 0 := hJ.ne'
  have hσa : (σs * ar / ar) ^ 2 = 1 := by
    rw [mul_div_assoc, div_self har.ne', mul_one]; rcases hσ with h | h <;> rw [h] <;> norm_num
  refine ⟨fun hBp => ?_, ?_, ?_, ?_⟩
  · have hq : 0 ≤ Bp / Bm := div_nonneg hBp.le hBpos.le
    rw [mul_pow, mul_pow, Real.sq_sqrt hq]
    have : Bp / Bm * pbm ^ 2 / (2 * Mb) + 1 / 2 * Mb * νb ^ 2 * (Bp / Bm * qbm ^ 2) =
        Bp / Bm * (pbm ^ 2 / (2 * Mb) + 1 / 2 * Mb * νb ^ 2 * qbm ^ 2) := by ring
    rw [this, ← hBm, div_mul_cancel₀ _ hBpos.ne']
  · rw [hdot]; field_simp; ring
  · simp only [Hr, Bp, Δσ, hσa]
    rw [hdot]
    field_simp
    ring
  · simp only [Lp]; abel

/-- Helper: Cauchy–Schwarz for vectors of Fin 3. -/
theorem dot_le_sqrt (a b : Fin 3 → ℝ) : |a ⬝ᵥ b| ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := by
  have h0 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
  rw [← Real.sqrt_mul h0]
  apply Real.abs_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa [dotProduct, sq] using this

/-- AF-13-4 (AF L707–723), class A: (II.27)–(II.28): the buffer bound and B_σ⁺ > 0 on every
branch ("No branch is deleted or reweighted"; P-AF-C1). -/
theorem AF_13_4 (q Ω Γc J Jmax Cn ER Bm Ewm Ewp : ℝ) (hJ : 0 < J) (hq : 0 < q) (hΓ : 0 < Γc)
    (hJmax : 0 ≤ Jmax) (Lm ΔJ : Fin 3 → ℝ)
    (hEm : q * Ω - Γc * q / 2 ≤ Ewm ∧ Ewm ≤ q * Ω + Γc * q / 2)
    (hEp : q * Ω - Γc * q / 2 ≤ Ewp ∧ Ewp ≤ q * Ω + Γc * q / 2)
    (hΔJ : Real.sqrt (ΔJ ⬝ᵥ ΔJ) ≤ 2 * Jmax) (hL : Real.sqrt (Lm ⬝ᵥ Lm) ≤ Cn + Jmax)
    (hprep : 0 < Bm ∧ Γc * q + (2 * (Cn + Jmax) * Jmax + 2 * Jmax ^ 2) / J < Bm + ER) :
    Ewp - Ewm - (Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J) ≤ Γc * q + (2 * (Cn + Jmax) * Jmax + 2 * Jmax ^ 2) / J ∧
      0 < Bm + ER - (Ewp - Ewm - (Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J)) := by
  have hcs := dot_le_sqrt Lm ΔJ
  have hsL : 0 ≤ Real.sqrt (Lm ⬝ᵥ Lm) := Real.sqrt_nonneg _
  have hsD : 0 ≤ Real.sqrt (ΔJ ⬝ᵥ ΔJ) := Real.sqrt_nonneg _
  have hDD : ΔJ ⬝ᵥ ΔJ = Real.sqrt (ΔJ ⬝ᵥ ΔJ) ^ 2 := by
    have h0 : 0 ≤ ΔJ ⬝ᵥ ΔJ := Finset.sum_nonneg (fun i _ => mul_self_nonneg (ΔJ i))
    rw [Real.sq_sqrt h0]
  have h1 : -(Lm ⬝ᵥ ΔJ) ≤ 2 * (Cn + Jmax) * Jmax := by
    have : -(Lm ⬝ᵥ ΔJ) ≤ Real.sqrt (Lm ⬝ᵥ Lm) * Real.sqrt (ΔJ ⬝ᵥ ΔJ) := by
      have := neg_abs_le (Lm ⬝ᵥ ΔJ); linarith [abs_le.mp hcs]
    have h2 : Real.sqrt (Lm ⬝ᵥ Lm) * Real.sqrt (ΔJ ⬝ᵥ ΔJ) ≤ (Cn + Jmax) * (2 * Jmax) :=
      mul_le_mul hL hΔJ hsD (le_trans hsL hL)
    linarith
  have h3 : ΔJ ⬝ᵥ ΔJ ≤ 4 * Jmax ^ 2 := by
    rw [hDD]; nlinarith
  have hbound : Ewp - Ewm - (Lm ⬝ᵥ ΔJ) / J + (ΔJ ⬝ᵥ ΔJ) / (2 * J) ≤
      Γc * q + (2 * (Cn + Jmax) * Jmax + 2 * Jmax ^ 2) / J := by
    have e1 : Ewp - Ewm ≤ Γc * q := by linarith [hEp.2, hEm.1]
    have e2 : -(Lm ⬝ᵥ ΔJ) / J ≤ 2 * (Cn + Jmax) * Jmax / J := div_le_div_of_nonneg_right h1 hJ.le
    have e3 : (ΔJ ⬝ᵥ ΔJ) / (2 * J) ≤ 2 * Jmax ^ 2 / J := by
      rw [div_le_div_iff₀ (by positivity) hJ]; nlinarith
    have : (2 * (Cn + Jmax) * Jmax + 2 * Jmax ^ 2) / J = 2 * (Cn + Jmax) * Jmax / J + 2 * Jmax ^ 2 / J :=
      add_div _ _ _
    rw [this]
    have : -(Lm ⬝ᵥ ΔJ) / J = -((Lm ⬝ᵥ ΔJ) / J) := neg_div _ _
    linarith
  exact ⟨hbound, by linarith [hprep.2]⟩

/-- AF-15-3 (AF L810–822), class A: (II.40)–(II.41): with E_w = qΩ − (Γq/2)d, the top energy 0 and
the "record" energy E_R, the complete energy is E_rest + qΩ + B* + E_R, independent of α, β
("an explicitly stated energy-balanced preparation"; P-AF-C1). -/
theorem AF_15_3 (Erest q Ω Γc Bs ER d : ℝ) :
    Erest + (q * Ω - Γc * (q / 2 * d)) + 0 + (Bs + Γc * q / 2 * d) + ER = Erest + q * Ω + Bs + ER := by
  ring

/-- AF-15-4 (AF L825–837), class A: (II.42)–(II.43), the trigger time and the two buffer energies;
the shares are the class shares w_σ of (II.22) (that they are probabilities is C-PHASE's, AF-8-2,
C-MD). -/
theorem AF_15_4 (q Ω Γc Bs ER ss d : ℝ) (hq : 0 < q) (hΓ : 0 < Γc) (hd : -1 ≤ d ∧ d ≤ 1) (hs : 0 < ss) :
    ss / (Γc * (9 / 2 * q + q / 2 * d)) = ss / (Γc * q * (9 / 2 + d / 2)) ∧
      Bs + Γc * q / 2 * d + ER - ((q * Ω - Γc * (q / 2)) - (q * Ω - Γc * (q / 2 * d))) = Bs + ER + Γc * q / 2 ∧
      Bs + Γc * q / 2 * d + ER - ((q * Ω + Γc * (q / 2)) - (q * Ω - Γc * (q / 2 * d))) = Bs + ER - Γc * q / 2 := by
  refine ⟨by ring_nf, by ring, by ring⟩

/-- AF-15-5 (AF L840–875), class A: exact rational arithmetic on the data of the Section 15 example,
read from AF L840 and the ledger L843–875 by `B_gen_data.py` into `Gemini.B.Data`: Γ = 2εω₁/9 = 1,
ω̄₁ = (1 − ε)ω₁, Ω = ω̄₁ + ω₂, τ* = 2/9 at d = 0, and every printed ledger column sums to 117.75
with each printed entry equal to the derived one. -/
theorem AF_15_5 :
    let ε := BData.af_eps
    let Γc : ℚ := 2 * ε * BData.af_omega / 9
    let Ω : ℚ := (1 - ε) * BData.af_omega + BData.af_omega
    Γc = 1 ∧ (1 - ε) * BData.af_omega = BData.af_omegabar1 ∧ Ω = BData.af_Omega ∧
      1 / (Γc * 1 * (9 / 2 + 0 / 2)) = BData.af_tau ∧
      -- before: E_w = qΩ (d = 0), top 0, buffer B*, "record" E_R
      BData.af_led_wave_before = 1 * Ω - Γc * 1 / 2 * 0 ∧ BData.af_led_buffer_before = BData.af_Bstar ∧
      BData.af_led_record_before = BData.af_ER ∧ BData.af_led_Erest_before = BData.af_Erest ∧
      -- after +: E_w = qΩ − Γq/2, buffer B* + E_R + Γq/2; after −: qΩ + Γq/2, B* + E_R − Γq/2
      BData.af_led_wave_plus = 1 * Ω - Γc * 1 / 2 ∧ BData.af_led_wave_minus = 1 * Ω + Γc * 1 / 2 ∧
      BData.af_led_buffer_plus = BData.af_Bstar + BData.af_ER + Γc * 1 / 2 ∧
      BData.af_led_buffer_minus = BData.af_Bstar + BData.af_ER - Γc * 1 / 2 ∧
      BData.af_led_record_plus = 0 ∧ BData.af_led_record_minus = 0 ∧
      BData.af_led_top_before = 0 ∧ BData.af_led_top_plus = 0 ∧ BData.af_led_top_minus = 0 ∧
      BData.af_led_Erest_plus = BData.af_Erest ∧ BData.af_led_Erest_minus = BData.af_Erest ∧
      BData.af_led_Erest_before + BData.af_led_wave_before + BData.af_led_top_before +
        BData.af_led_buffer_before + BData.af_led_record_before = BData.af_led_total_before ∧
      BData.af_led_Erest_plus + BData.af_led_wave_plus + BData.af_led_top_plus +
        BData.af_led_buffer_plus + BData.af_led_record_plus = BData.af_led_total_plus ∧
      BData.af_led_Erest_minus + BData.af_led_wave_minus + BData.af_led_top_minus +
        BData.af_led_buffer_minus + BData.af_led_record_minus = BData.af_led_total_minus ∧
      BData.af_led_total_before = 471 / 4 ∧ BData.af_led_total_plus = 471 / 4 ∧
      BData.af_led_total_minus = 471 / 4 ∧
      BData.af_led_angmom_before = 0 ∧ BData.af_led_angmom_plus = 0 ∧ BData.af_led_angmom_minus = 0 := by
  intro ε Γc Ω
  simp only [ε, Γc, Ω, BData.af_eps, BData.af_omega, BData.af_omegabar1, BData.af_Omega, BData.af_tau,
    BData.af_led_wave_before, BData.af_led_buffer_before, BData.af_led_record_before,
    BData.af_led_Erest_before, BData.af_led_wave_plus, BData.af_led_wave_minus,
    BData.af_led_buffer_plus, BData.af_led_buffer_minus, BData.af_led_record_plus,
    BData.af_led_record_minus, BData.af_led_top_before, BData.af_led_top_plus,
    BData.af_led_top_minus, BData.af_led_Erest_plus, BData.af_led_Erest_minus,
    BData.af_led_total_before, BData.af_led_total_plus, BData.af_led_total_minus,
    BData.af_led_angmom_before, BData.af_led_angmom_plus, BData.af_led_angmom_minus,
    BData.af_Bstar, BData.af_ER, BData.af_Erest]
  norm_num

/-- AF-15-5, the shares at α = β = 1/√2: |1/√2|² = 1/2. -/
theorem AF_15_5_half : Complex.normSq ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [Complex.normSq_ofReal, div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ## Stage 2: the Gaussian, the worked array (22), the bounds of §15, and linear-algebra B claims -/

/-- AF-14-1 (AF L725–735), class B: ∫p_σ d³x = 1 (mathlib's Gaussian integral on ℝ³); the rest of
AF-14-1 ("every event preserves E, X, P. Therefore e⁺ = e⁻ pointwise", and N⁺ = N⁻) is AF_8_5. -/
theorem AF_14_1 (σ : ℝ) (hσ : 0 < σ) : ∫ x : E3, pσ σ x = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E3) (b := 1 / (2 * σ ^ 2))
    (by positivity)
  rw [finrank_euclideanSpace_fin] at h
  simp only [pσ]
  rw [integral_div]
  have e : (fun x : E3 => Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) =
      fun x => Real.exp (-(1 / (2 * σ ^ 2)) * ‖x‖ ^ 2) := by
    funext x; congr 1; ring
  rw [e, h, show π / (1 / (2 * σ ^ 2)) = 2 * π * σ ^ 2 by field_simp]
  push_cast
  exact div_self (by positivity)

/-- Helper: the coordinate Laplacian is linear on finite combinations of C² functions. -/
theorem lap3_lincomb {m : ℕ} (w : Fin m → ℝ) (u : Fin m → E3 → ℝ) (hu : ∀ h, ContDiff ℝ 2 (u h))
    (x : E3) : lap3 (fun y => ∑ h, w h * u h y) x = ∑ h, w h * lap3 (u h) x := by
  have hd1 : ∀ h y, DifferentiableAt ℝ (u h) y := fun h y => (hu h).differentiable (by norm_num) y
  have hfd : ∀ y, fderiv ℝ (fun y => ∑ h, w h * u h y) y = ∑ h, w h • fderiv ℝ (u h) y := by
    intro y
    rw [fderiv_fun_sum (fun h _ => ((hd1 h y).const_mul (w h)))]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [fderiv_const_mul (hd1 h y)]
  have hd2 : ∀ h (i : Fin 3), DifferentiableAt ℝ
      (fun y => fderiv ℝ (u h) y (EuclideanSpace.single i 1)) x := by
    intro h i
    have : ContDiff ℝ 1 (fderiv ℝ (u h)) := (hu h).fderiv_right (by norm_num)
    exact (this.differentiable (by norm_num) x).clm_apply (differentiableAt_const _)
  unfold lap3
  simp only [hfd, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul]
  have : ∀ i : Fin 3, fderiv ℝ (fun y => ∑ h, w h * fderiv ℝ (u h) y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = ∑ h, w h * fderiv ℝ (fun y => fderiv ℝ (u h) y
        (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
    intro i
    rw [fderiv_fun_sum (fun h _ => (hd2 h i).const_mul (w h))]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [fderiv_const_mul (hd2 h i)]
    simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]

/-- AF-12-10, with the field equation (II.H6), class A: for a finite family with Σw = 1 and
Δu_h = 2πκe_hu_h (P-AF-FG1), Δū = 2πκ(ēū + C_eu). -/
theorem AF_12_10_pde {m : ℕ} (κ : ℝ) (w : Fin m → ℝ) (hw : ∑ h, w h = 1) (e u : Fin m → E3 → ℝ)
    (hu : ∀ h, ContDiff ℝ 2 (u h)) (heq : ∀ h x, lap3 (u h) x = 2 * π * κ * e h x * u h x) (x : E3) :
    lap3 (fun y => ∑ h, w h * u h y) x = 2 * π * κ * ((∑ h, w h * e h x) * (∑ h, w h * u h x) +
      ∑ h, w h * (e h x - ∑ h', w h' * e h' x) * (u h x - ∑ h', w h' * u h' x)) := by
  rw [lap3_lincomb w u hu x]
  simp only [heq]
  exact AF_12_10 κ w (fun h => e h x) (fun h => u h x) hw

/-- The array (22) over three binary indices, with the squared moduli generated from AF L223
(`Gemini.B.Data`) and the phases 1, i, −1, 1 of the same line. -/
noncomputable def c22 : (Fin 3 → Fin 2) → ℂ := fun a =>
  if a = ![0, 0, 0] then (Real.sqrt (BData.af_w000 : ℝ) : ℂ)
  else if a = ![0, 1, 1] then Complex.I * Real.sqrt (BData.af_w011 : ℝ)
  else if a = ![1, 0, 0] then -(Real.sqrt (BData.af_w100 : ℝ) : ℂ)
  else if a = ![1, 1, 1] then (Real.sqrt (BData.af_w111 : ℝ) : ℂ) else 0

theorem vec3_eq (a : Fin 3 → Fin 2) (x y z : Fin 2) : a = ![x, y, z] ↔ a 0 = x ∧ a 1 = y ∧ a 2 = z := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2]

theorem c22_normSq (a : Fin 3 → Fin 2) : Complex.normSq (c22 a) =
    (if a = ![0, 0, 0] then (BData.af_w000 : ℝ) else 0) + (if a = ![0, 1, 1] then (BData.af_w011 : ℝ) else 0) +
    (if a = ![1, 0, 0] then (BData.af_w100 : ℝ) else 0) + (if a = ![1, 1, 1] then (BData.af_w111 : ℝ) else 0) := by
  have hw : ∀ q : ℚ, 0 ≤ q → Complex.normSq (Real.sqrt (q : ℝ) : ℂ) = q := fun q hq => by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by exact_mod_cast hq)]
  have p000 : (0 : ℚ) ≤ BData.af_w000 := by norm_num [BData.af_w000]
  have p011 : (0 : ℚ) ≤ BData.af_w011 := by norm_num [BData.af_w011]
  have p100 : (0 : ℚ) ≤ BData.af_w100 := by norm_num [BData.af_w100]
  have p111 : (0 : ℚ) ≤ BData.af_w111 := by norm_num [BData.af_w111]
  unfold c22
  simp only [vec3_eq]
  split_ifs <;> simp_all [Complex.normSq_mul, Complex.normSq_neg, hw]

/-- AF-5-4 (AF L219–235), class A: Eqs. (22)–(23): the squared norm is one; det C = √0.12 + i√0.02
(values generated from AF L223, L229); it is nonzero; so Ψ is not a product across the first
index (a product has a coefficient matrix of rank ≤ 1, det 0). Its interaction and frame update are
the same combinations (AF_5_1, AF_3_3_linear). -/
theorem AF_5_4 :
    ip c22 c22 = 1 ∧
      (!![c22 ![0, 0, 0], c22 ![0, 1, 1]; c22 ![1, 0, 0], c22 ![1, 1, 1]]).det
        = (Real.sqrt (BData.af_detRe2 : ℝ) : ℂ) + Complex.I * Real.sqrt (BData.af_detIm2 : ℝ) ∧
      ((Real.sqrt (BData.af_detRe2 : ℝ) : ℂ) + Complex.I * Real.sqrt (BData.af_detIm2 : ℝ)) ≠ 0 ∧
      ¬ ∃ (u : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ), ∀ a : Fin 3 → Fin 2, c22 a = u (a 0) * v (a 1) (a 2) := by
  have v1 : c22 ![0, 0, 0] = (Real.sqrt (BData.af_w000 : ℝ) : ℂ) := by simp [c22]
  have v2 : c22 ![0, 1, 1] = Complex.I * Real.sqrt (BData.af_w011 : ℝ) := by simp [c22, vec3_eq]
  have v3 : c22 ![1, 0, 0] = -(Real.sqrt (BData.af_w100 : ℝ) : ℂ) := by simp [c22, vec3_eq]
  have v4 : c22 ![1, 1, 1] = (Real.sqrt (BData.af_w111 : ℝ) : ℂ) := by simp [c22, vec3_eq]
  have hdet : (!![c22 ![0, 0, 0], c22 ![0, 1, 1]; c22 ![1, 0, 0], c22 ![1, 1, 1]]).det
      = (Real.sqrt (BData.af_detRe2 : ℝ) : ℂ) + Complex.I * Real.sqrt (BData.af_detIm2 : ℝ) := by
    rw [Matrix.det_fin_two_of, v1, v2, v3, v4]
    have e1 : Real.sqrt (BData.af_detRe2 : ℝ) = Real.sqrt (BData.af_w000 : ℝ) * Real.sqrt (BData.af_w111 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num [BData.af_w000])]
      norm_num [BData.af_detRe2, BData.af_w000, BData.af_w111]
    have e2 : Real.sqrt (BData.af_detIm2 : ℝ) = Real.sqrt (BData.af_w011 : ℝ) * Real.sqrt (BData.af_w100 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num [BData.af_w011])]
      norm_num [BData.af_detIm2, BData.af_w011, BData.af_w100]
    rw [e1, e2]; push_cast; ring
  have hne : ((Real.sqrt (BData.af_detRe2 : ℝ) : ℂ) + Complex.I * Real.sqrt (BData.af_detIm2 : ℝ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    have hp : 0 < Real.sqrt (BData.af_detRe2 : ℝ) := Real.sqrt_pos.mpr (by norm_num [BData.af_detRe2])
    linarith
  refine ⟨?_, hdet, hne, ?_⟩
  · rw [ip_self]
    simp only [c22_normSq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num [BData.af_w000, BData.af_w011, BData.af_w100, BData.af_w111]
  · rintro ⟨u, v, h⟩
    apply hne
    rw [← hdet, Matrix.det_fin_two_of, h, h, h, h]
    simp
    ring

/-- AF-8-3 (AF L380–386), class A: selection by the first index of (22): the class shares are 1/2
and 1/2; the selected states are (41) (values generated from AF L383); the remaining two indices
are still entangled (no product form for either class). P-AF-C1; the author's setup on the collapse
is stated in the module header. -/
theorem AF_8_3 :
    (∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Fin 2 => a 0 = 0), Complex.normSq (c22 a)) = 1 / 2 ∧
    (∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Fin 2 => a 0 = 1), Complex.normSq (c22 a)) = 1 / 2 ∧
    c22 ![0, 0, 0] / (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt (BData.af_s000 : ℝ) : ℂ) ∧
    c22 ![0, 1, 1] / (Real.sqrt (1 / 2) : ℂ) = Complex.I * Real.sqrt (BData.af_s011 : ℝ) ∧
    c22 ![1, 0, 0] / (Real.sqrt (1 / 2) : ℂ) = -(Real.sqrt (BData.af_s100 : ℝ) : ℂ) ∧
    c22 ![1, 1, 1] / (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt (BData.af_s111 : ℝ) : ℂ) ∧
    (∀ s : Fin 2, ¬ ∃ u v : Fin 2 → ℂ, ∀ j k : Fin 2, c22 ![s, j, k] = u j * v k) := by
  -- √x / √(1/2) = √(2x), with 2x the printed squared modulus of (41)
  have hq : ∀ x y : ℚ, 0 ≤ x → (x : ℝ) * 2 = y →
      (Real.sqrt (x : ℝ) : ℂ) / (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt (y : ℝ) : ℂ) := by
    intro x y hx hxy
    rw [← Complex.ofReal_div, ← Real.sqrt_div (Rat.cast_nonneg.mpr hx), ← hxy]
    congr 2; field_simp
  have v1 : c22 ![0, 0, 0] = (Real.sqrt (BData.af_w000 : ℝ) : ℂ) := by simp [c22]
  have v2 : c22 ![0, 1, 1] = Complex.I * Real.sqrt (BData.af_w011 : ℝ) := by simp [c22, vec3_eq]
  have v3 : c22 ![1, 0, 0] = -(Real.sqrt (BData.af_w100 : ℝ) : ℂ) := by simp [c22, vec3_eq]
  have v4 : c22 ![1, 1, 1] = (Real.sqrt (BData.af_w111 : ℝ) : ℂ) := by simp [c22, vec3_eq]
  have z1 : c22 ![0, 0, 1] = 0 := by simp [c22, vec3_eq]
  have z2 : c22 ![0, 1, 0] = 0 := by simp [c22, vec3_eq]
  have z3 : c22 ![1, 0, 1] = 0 := by simp [c22, vec3_eq]
  have z4 : c22 ![1, 1, 0] = 0 := by simp [c22, vec3_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [c22_normSq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and]
    norm_num [BData.af_w000, BData.af_w011]
  · simp only [c22_normSq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and]
    norm_num [BData.af_w100, BData.af_w111]
  · rw [v1, hq BData.af_w000 BData.af_s000 (by norm_num [BData.af_w000])
      (by norm_num [BData.af_w000, BData.af_s000])]
  · rw [v2, mul_div_assoc, hq BData.af_w011 BData.af_s011 (by norm_num [BData.af_w011])
      (by norm_num [BData.af_w011, BData.af_s011])]
  · rw [v3, neg_div, hq BData.af_w100 BData.af_s100 (by norm_num [BData.af_w100])
      (by norm_num [BData.af_w100, BData.af_s100])]
  · rw [v4, hq BData.af_w111 BData.af_s111 (by norm_num [BData.af_w111])
      (by norm_num [BData.af_w111, BData.af_s111])]
  · intro s
    rintro ⟨u, v, h⟩
    have key : c22 ![s, 0, 0] * c22 ![s, 1, 1] = c22 ![s, 0, 1] * c22 ![s, 1, 0] := by
      rw [h, h, h, h]; ring
    have p1 : (0 : ℝ) < Real.sqrt (BData.af_w000 : ℝ) := Real.sqrt_pos.mpr (by norm_num [BData.af_w000])
    have p2 : (0 : ℝ) < Real.sqrt (BData.af_w011 : ℝ) := Real.sqrt_pos.mpr (by norm_num [BData.af_w011])
    have p3 : (0 : ℝ) < Real.sqrt (BData.af_w100 : ℝ) := Real.sqrt_pos.mpr (by norm_num [BData.af_w100])
    have p4 : (0 : ℝ) < Real.sqrt (BData.af_w111 : ℝ) := Real.sqrt_pos.mpr (by norm_num [BData.af_w111])
    fin_cases s
    · simp only [Fin.zero_eta, Fin.isValue] at key
      rw [v1, v2, z1, z2, mul_zero] at key
      have : (Real.sqrt (BData.af_w000 : ℝ) : ℂ) * (Complex.I * Real.sqrt (BData.af_w011 : ℝ)) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast p1.ne') (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast p2.ne'))
      exact this key
    · simp only [Fin.mk_one, Fin.isValue] at key
      rw [v3, v4, z3, z4, mul_zero] at key
      have : -(Real.sqrt (BData.af_w100 : ℝ) : ℂ) * (Real.sqrt (BData.af_w111 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast p3.ne')) (by exact_mod_cast p4.ne')
      exact this key

/-- AF-4-2 (AF L151–160), class B: Eq. (14), linearity of the overlap integral for a kernel and a
measure for which the integrals exist (the same measure and kernel in all three terms, the
in-domain condition; P-AF-OVL). -/
theorem AF_4_2 {Q : Type*} [MeasurableSpace Q] (μΓ : Measure Q) (Kk : Q → Q → ℂ) (Ψ₁ Ψ₂ : Q → ℂ)
    (α β : ℂ) (q : Q) (h₁ : Integrable (fun q' => Kk q q' * Ψ₁ q') μΓ)
    (h₂ : Integrable (fun q' => Kk q q' * Ψ₂ q') μΓ) :
    ∫ q', Kk q q' * (α * Ψ₁ q' + β * Ψ₂ q') ∂μΓ
      = α * ∫ q', Kk q q' * Ψ₁ q' ∂μΓ + β * ∫ q', Kk q q' * Ψ₂ q' ∂μΓ := by
  have e : (fun q' => Kk q q' * (α * Ψ₁ q' + β * Ψ₂ q')) =
      fun q' => α * (Kk q q' * Ψ₁ q') + β * (Kk q q' * Ψ₂ q') := by funext q'; ring
  rw [e, integral_add (h₁.const_mul α) (h₂.const_mul β), integral_const_mul, integral_const_mul]

/-- AF-12-8 (AF L603–615), class B: (II.H4), the pushforward of a preparation measure through the
complete history map and the readout is affine in the measure, for every measurable Φ — linear or
not (P-AF-HIST). -/
theorem AF_12_8 {H S : Type*} [MeasurableSpace H] [MeasurableSpace S] (Φ : H → H) (Rout : H → S)
    (hΦ : Measurable Φ) (hR : Measurable Rout) (μ₁ μ₂ : Measure H) (θ : ENNReal) (hθ : θ ≤ 1) :
    Measure.map (Rout ∘ Φ) (θ • μ₁ + (1 - θ) • μ₂)
      = θ • Measure.map (Rout ∘ Φ) μ₁ + (1 - θ) • Measure.map (Rout ∘ Φ) μ₂ := by
  rw [Measure.map_add _ _ (hR.comp hΦ), Measure.map_smul, Measure.map_smul]
  all_goals exact (hR.comp hΦ).aemeasurable

/-- AF-3-3 (AF L119–128), class B, first part: (10), the linearity of the updated generator K̃. -/
theorem AF_3_3_linear {m : ℕ} (Kt : Matrix (Fin m) (Fin m) ℂ) (α β : ℂ) (b₁ b₂ : Fin m → ℂ) :
    Kt *ᵥ (α • b₁ + β • b₂) = α • (Kt *ᵥ b₁) + β • (Kt *ᵥ b₂) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- AF-3-3, second part: two successive amplitude-independent updates (U₁, η₁), (U₂, η₂) compose to
one update of the form (8) with the frame U₂U₁, the clock rate η₁η₂ and the composed frame's
derivative U₂'U₁ + η₂U₂U₁' ("Repeated such updates preserve it by composition"; P-AF-C1). -/
theorem AF_3_3_compose {m : ℕ} (K U₁ U₁d U₂ U₂d : Matrix (Fin m) (Fin m) ℂ) (η₁ η₂ : ℝ)
    (h₁ : IsUnit U₁.det) (h₂ : IsUnit U₂.det) :
    (η₂ : ℂ) • (U₂ * ((η₁ : ℂ) • (U₁ * K * U₁⁻¹) + Complex.I • (U₁d * U₁⁻¹)) * U₂⁻¹)
        + Complex.I • (U₂d * U₂⁻¹)
      = ((η₁ * η₂ : ℝ) : ℂ) • ((U₂ * U₁) * K * (U₂ * U₁)⁻¹)
        + Complex.I • ((U₂d * U₁ + (η₂ : ℂ) • (U₂ * U₁d)) * (U₂ * U₁)⁻¹) := by
  rw [Matrix.mul_inv_rev]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ h₁]
  push_cast
  simp only [smul_add, smul_smul]
  abel_nf
  rw [mul_comm (η₁ : ℂ) (η₂ : ℂ), mul_comm Complex.I (η₂ : ℂ)]
  abel

/-- AF-15-6 (AF L877; RT AF L938), class A, conditional on AF-14-5's bound (II.33) for the meaning
of u_min (this theorem is the arithmetic of a = (κE/(2σ))√(2/π) with κE/σ = 0.02 and of its
consequences; the bound u ≥ u_min itself is AF_14_5, conditional on AF-14-3, C-ML E-49): each
printed number (generated from AF L877 and L938) holds in its stated direction and lies within half
a unit of its last printed digit, with mathlib's 20-digit bounds on π. -/
theorem AF_15_6 :
    let a := ((BData.af_kEs : ℚ) : ℝ) / 2 * Real.sqrt (2 / π)
    let umin := (1 - 2 * a) / (1 - a)
    (BData.af_a_digits : ℝ) ≤ a ∧ a < (BData.af_a_digits : ℝ) + 1 / 10 ^ 12 ∧ a < 1 / 2 ∧
      (BData.af_umin : ℝ) ≤ umin ∧ umin - (BData.af_umin : ℝ) < (BData.af_tol12 : ℝ) ∧
      (BData.af_u_digits8 : ℝ) ≤ umin ∧
      (BData.af_Nmin : ℝ) ≤ umin ^ 2 ∧ umin ^ 2 - (BData.af_Nmin : ℝ) < (BData.af_tol12 : ℝ) ∧
      (BData.af_Tlow : ℝ) ≤ (BData.af_tau : ℝ) ∧ (BData.af_tau : ℝ) / umin ^ 2 ≤ (BData.af_Thigh : ℝ) ∧
      (BData.af_Thigh : ℝ) - (BData.af_tau : ℝ) / umin ^ 2 < (BData.af_tol12 : ℝ) := by
  intro a umin
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  have hpi0 : 0 < π := Real.pi_pos
  -- bounds on √(2/π)
  have hsL : (0.797884560802865 : ℝ) ≤ Real.sqrt (2 / π) := by
    rw [Real.le_sqrt' (by norm_num), le_div_iff₀ hpi0]
    nlinarith
  have hsH : Real.sqrt (2 / π) < (0.797884560802866 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hpi0]
    nlinarith
  have ha : a = Real.sqrt (2 / π) / 100 := by
    simp only [a, BData.af_kEs]; push_cast; ring
  have haL : (0.00797884560802865 : ℝ) ≤ a := by rw [ha]; linarith
  have haH : a < (0.00797884560802866 : ℝ) := by rw [ha]; linarith
  -- u is decreasing in a
  have huL : (1 - 2 * 0.00797884560802866) / (1 - 0.00797884560802866) ≤ umin := by
    simp only [umin]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have huH : umin ≤ (1 - 2 * 0.00797884560802865) / (1 - 0.00797884560802865) := by
    simp only [umin]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hupos : 0 < umin := lt_of_lt_of_le (by norm_num) huL
  have hu2L : ((1 - 2 * 0.00797884560802866) / (1 - 0.00797884560802866) : ℝ) ^ 2 ≤ umin ^ 2 :=
    pow_le_pow_left₀ (by norm_num) huL 2
  have hu2H : umin ^ 2 ≤ ((1 - 2 * 0.00797884560802865) / (1 - 0.00797884560802865) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hupos.le huH 2
  have hT1 : (2 / 9 : ℝ) / umin ^ 2 ≤ (2 / 9) / ((1 - 2 * 0.00797884560802866) / (1 - 0.00797884560802866)) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu2L
  have hT2 : (2 / 9) / ((1 - 2 * 0.00797884560802865) / (1 - 0.00797884560802865) : ℝ) ^ 2 ≤ (2 / 9 : ℝ) / umin ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hu2H
  simp only [BData.af_a_digits, BData.af_umin, BData.af_tol12, BData.af_u_digits8, BData.af_Nmin,
    BData.af_Tlow, BData.af_tau, BData.af_Thigh]
  push_cast
  norm_num at huL huH hu2L hu2H hT1 hT2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by norm_num, by linarith, by linarith⟩

/-! ## Stage 3: slot actions on joint arrays (P-AF-J13), (II.1)–(II.8), (II.22), §15 -/

/-- The slot-i action of a one-slot matrix on joint arrays (the operator whose matrix is (II.1)). -/
noncomputable def slotAct {n d : ℕ} (i : Fin n) (k : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ :=
  fun a => ∑ s, k (a i) s * c (Function.update a i s)
/-- The two-slot action (the operator whose matrix is (II.2)), i ≠ j. -/
noncomputable def slotAct2 {n d : ℕ} (i j : Fin n) (k : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (c : (Fin n → Fin d) → ℂ) : (Fin n → Fin d) → ℂ :=
  fun a => ∑ s : Fin d × Fin d, k (a i, a j) s * c (Function.update (Function.update a i s.1) j s.2)

section slots
variable {n d : ℕ}

theorem slotAct_add_left (i : Fin n) (k₁ k₂ : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) :
    slotAct i (k₁ + k₂) c = slotAct i k₁ c + slotAct i k₂ c := by
  funext a; simp [slotAct, add_mul, Finset.sum_add_distrib]
theorem slotAct_smul_left (i : Fin n) (z : ℂ) (k : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) :
    slotAct i (z • k) c = z • slotAct i k c := by
  funext a; simp [slotAct, Finset.mul_sum, mul_assoc]
theorem slotAct_sub_left (i : Fin n) (k₁ k₂ : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) :
    slotAct i (k₁ - k₂) c = slotAct i k₁ c - slotAct i k₂ c := by
  funext a; simp [slotAct, sub_mul, Finset.sum_sub_distrib]
theorem slotAct_sum_left {ι : Type*} (s : Finset ι) (i : Fin n) (f : ι → Matrix (Fin d) (Fin d) ℂ)
    (c : (Fin n → Fin d) → ℂ) : slotAct i (∑ j ∈ s, f j) c = ∑ j ∈ s, slotAct i (f j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => funext a; simp [slotAct]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, slotAct_add_left, ih]
theorem slotAct_add_right (i : Fin n) (k : Matrix (Fin d) (Fin d) ℂ) (c₁ c₂ : (Fin n → Fin d) → ℂ) :
    slotAct i k (c₁ + c₂) = slotAct i k c₁ + slotAct i k c₂ := by
  funext a; simp [slotAct, mul_add, Finset.sum_add_distrib]
theorem slotAct_smul_right (i : Fin n) (k : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) (c : (Fin n → Fin d) → ℂ) :
    slotAct i k (z • c) = z • slotAct i k c := by
  funext a; simp [slotAct, Finset.mul_sum, mul_left_comm]
theorem slotAct_one (i : Fin n) (c : (Fin n → Fin d) → ℂ) : slotAct i 1 c = c := by
  funext a; simp [slotAct, Matrix.one_apply]
theorem slotAct_mul (i : Fin n) (M N : Matrix (Fin d) (Fin d) ℂ) (c : (Fin n → Fin d) → ℂ) :
    slotAct i (M * N) c = slotAct i M (slotAct i N c) := by
  funext a
  simp only [slotAct, Matrix.mul_apply, Function.update_self, Function.update_idem, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  ring
theorem slotAct_single (i : Fin n) (M : Matrix (Fin d) (Fin d) ℂ) (b : Fin n → Fin d) :
    slotAct i M (Pi.single b 1) = ∑ s, M s (b i) • Pi.single (Function.update b i s) 1 := by
  funext a
  simp only [slotAct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (b i), Finset.sum_eq_single (a i)]
  · by_cases h : ∀ j, j ≠ i → a j = b j
    · have h1 : Function.update a i (b i) = b := by
        rw [Function.update_eq_iff]; exact ⟨rfl, h⟩
      have h2 : a = Function.update b i (a i) := by
        rw [Function.eq_update_iff]; exact ⟨rfl, h⟩
      simp [h1, ← h2]
    · have h1 : Function.update a i (b i) ≠ b := by
        rw [Ne, Function.update_eq_iff]; exact fun hh => h hh.2
      have h2 : a ≠ Function.update b i (a i) := by
        rw [Ne, Function.eq_update_iff]; exact fun hh => h hh.2
      simp [h1, h2]
  · intro s _ hs
    have : a ≠ Function.update b i s := by
      intro h; apply hs; rw [h, Function.update_self]
    simp [this]
  · simp
  · intro s _ hs
    have : Function.update a i s ≠ b := by
      intro h; apply hs; rw [← h, Function.update_self]
    simp [this]
  · simp

end slots

/-- AF-11-1 (AF L423–439), class A: (II.1), the matrix entries K_ab = (K e_b)(a) of the slot-i
action are k_{a_i b_i}Π_{j≠i}δ_{a_j b_j} (P-AF-J13). -/
theorem AF_11_1 {n d : ℕ} (i : Fin n) (k : Matrix (Fin d) (Fin d) ℂ) (a b : Fin n → Fin d) :
    slotAct i k (Pi.single b 1) a = k (a i) (b i) * ∏ j ∈ Finset.univ.erase i, (if a j = b j then 1 else 0) := by
  simp only [slotAct, Pi.single_apply]
  rw [Finset.sum_eq_single (b i)]
  · rw [Finset.prod_boole]
    congr 1
    by_cases h : ∀ j ∈ Finset.univ.erase i, a j = b j
    · have h1 : Function.update a i (b i) = b := by
        rw [Function.update_eq_iff]
        exact ⟨rfl, fun j hj => h j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)⟩
      rw [if_pos h1, if_pos h]
    · have h1 : Function.update a i (b i) ≠ b := by
        rw [Ne, Function.update_eq_iff]
        exact fun hh => h fun j hj => hh.2 j (Finset.ne_of_mem_erase hj)
      simp only [h1, if_false, h]
  · intro s _ hs
    have : Function.update a i s ≠ b := by
      intro h; apply hs; rw [← h, Function.update_self]
    simp [this]
  · simp

/-- AF-11-1, (II.2), class A: the two-slot analogue, i ≠ j. -/
theorem AF_11_1_two {n d : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (a b : Fin n → Fin d) :
    slotAct2 i j k (Pi.single b 1) a
      = k (a i, a j) (b i, b j) * ∏ l ∈ (Finset.univ.erase i).erase j, (if a l = b l then 1 else 0) := by
  simp only [slotAct2, Pi.single_apply]
  rw [Finset.sum_eq_single (b i, b j)]
  · rw [Finset.prod_boole]
    congr 1
    have hiff : Function.update (Function.update a i (b i)) j (b j) = b ↔
        ∀ l ∈ (Finset.univ.erase i).erase j, a l = b l := by
      constructor
      · intro h l hl
        have hlj := Finset.ne_of_mem_erase hl
        have hli := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        have := congrFun h l
        rwa [Function.update_of_ne hlj, Function.update_of_ne hli] at this
      · intro h
        funext l
        by_cases hlj : l = j
        · subst hlj; simp
        · rw [Function.update_of_ne hlj]
          by_cases hli : l = i
          · subst hli; simp
          · rw [Function.update_of_ne hli]
            exact h l (Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩⟩)
    by_cases h : ∀ l ∈ (Finset.univ.erase i).erase j, a l = b l
    · rw [if_pos (hiff.mpr h), if_pos h]
    · have h1 := mt hiff.mp h
      simp only [h1, if_false, h]
  · rintro ⟨s₁, s₂⟩ _ hs
    have : Function.update (Function.update a i s₁) j s₂ ≠ b := by
      intro h
      apply hs
      have hj := congrFun h j
      have hi := congrFun h i
      rw [Function.update_self] at hj
      rw [Function.update_of_ne hij, Function.update_self] at hi
      rw [← hi, ← hj]
    simp [this]
  · simp

noncomputable def σv : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
noncomputable def nσ (nv : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ k, (nv k : ℂ) • σv k
/-- S_i = (q/2)c†σ^(i)c (II.6). -/
noncomputable def Sread {n : ℕ} (q : ℝ) (i : Fin n) (c : (Fin n → Fin 2) → ℂ) : Fin 3 → ℝ :=
  fun k => q / 2 * (ip c (slotAct i (σv k) c)).re
/-- K(R)c = Ωc − (Γ/2)(n·σ^(1))c (II.7), with n = R e₃ given as `nv`. -/
noncomputable def KR {n : ℕ} (Ω Γc : ℝ) (i₁ : Fin n) (nv : Fin 3 → ℝ) (c : (Fin n → Fin 2) → ℂ) :
    (Fin n → Fin 2) → ℂ :=
  fun a => Ω * c a - Γc / 2 * slotAct i₁ (nσ nv) c a

theorem ip_sum_right {ι κ : Type*} [Fintype ι] (s : Finset κ) (x : ι → ℂ) (f : κ → ι → ℂ) :
    ip x (∑ k ∈ s, f k) = ∑ k ∈ s, ip x (f k) := by
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- AF-11-3 (AF L453–482), class A: E_w = q c†K(R)c = qΩ − Γ n·S₁ (II.8), for every normalized
joint array (P-AF-J13, P-AF-C1); K(R) is slot-1 local plus a scalar and maps the joint space to
itself (by its definition). -/
theorem AF_11_3 {n : ℕ} (hn : 0 < n) (q Ω Γc : ℝ) (nv : Fin 3 → ℝ) (c : (Fin n → Fin 2) → ℂ)
    (hc : ip c c = 1) :
    q * (ip c (KR Ω Γc ⟨0, hn⟩ nv c)).re = q * Ω - Γc * ∑ k, nv k * Sread q ⟨0, hn⟩ c k := by
  have hK : KR Ω Γc ⟨0, hn⟩ nv c = (Ω : ℂ) • c - ((Γc / 2 : ℝ) : ℂ) • slotAct ⟨0, hn⟩ (nσ nv) c := by
    funext a; simp [KR]
  rw [hK, ip_sub_right, ip_smul_right, ip_smul_right, hc, nσ, slotAct_sum_left, ip_sum_right]
  simp only [slotAct_smul_left, ip_smul_right, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul,
    mul_one, Complex.ofReal_re, Sread]
  rw [mul_sub, sub_right_inj]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem nσ_explicit (nv : Fin 3 → ℝ) :
    nσ nv = !![(nv 2 : ℂ), nv 0 - Complex.I * nv 1; nv 0 + Complex.I * nv 1, -(nv 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nσ, σv, Fin.sum_univ_three] <;> ring

theorem nσ_sq (nv : Fin 3 → ℝ) (hn : ∑ k, nv k ^ 2 = 1) : nσ nv * nσ nv = 1 := by
  rw [nσ_explicit]
  simp only [Fin.sum_univ_three] at hn
  have hn' : ((nv 0 : ℂ) ^ 2 + (nv 1 : ℂ) ^ 2 + (nv 2 : ℂ) ^ 2) = 1 := by exact_mod_cast hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> linear_combination hn'

theorem nσ_herm (nv : Fin 3 → ℝ) : (nσ nv).conjTranspose = nσ nv := by
  rw [nσ_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring

/-- AF-13-2 (AF L658–671), class A: P_σ = ½(I + σn·σ^(1)) (II.22) for a unit vector n is an
orthogonal projector, P₊ + P₋ = I, and P_σ keeps exactly the σ-eigencomponent of slot 1: so the
selection preserves every within-class coefficient ratio and introduces no forbidden joint
component (P-AF-C1; the author's setup on the collapse is in the module header). -/
theorem AF_13_2 {n : ℕ} (i₁ : Fin n) (nv : Fin 3 → ℝ) (hn : ∑ k, nv k ^ 2 = 1) (σs : ℝ)
    (hσ : σs = 1 ∨ σs = -1) :
    let P := (1 / 2 : ℂ) • (1 + (σs : ℂ) • nσ nv)
    P * P = P ∧ P.conjTranspose = P ∧ (1 / 2 : ℂ) • (1 + nσ nv) + (1 / 2 : ℂ) • (1 - nσ nv) = 1 ∧
      ∀ c : (Fin n → Fin 2) → ℂ, slotAct i₁ (nσ nv) (slotAct i₁ P c) = (σs : ℂ) • slotAct i₁ P c ∧
        (slotAct i₁ (nσ nv) c = (σs : ℂ) • c → slotAct i₁ P c = c) := by
  intro P
  have hN := nσ_sq nv hn
  have hσ2 : (σs : ℂ) * σs = 1 := by rcases hσ with h | h <;> simp [h]
  have hP : P = (1 / 2 : ℂ) • (1 + (σs : ℂ) • nσ nv) := rfl
  have hNP : nσ nv * P = (σs : ℂ) • P := by
    simp only [P, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hN, smul_add, smul_smul]
    rw [show (σs : ℂ) * (1 / 2 * σs) = 1 / 2 by linear_combination (1 / 2 : ℂ) * hσ2,
      mul_comm (σs : ℂ) (1 / 2)]
    abel
  refine ⟨?_, ?_, ?_, fun c => ⟨?_, fun hc => ?_⟩⟩
  · have e1 : P * P = (1 / 2 : ℂ) • (1 * P + (σs : ℂ) • (nσ nv * P)) := by
      rw [hP]; simp only [Matrix.smul_mul, Matrix.add_mul]
    rw [e1, Matrix.one_mul, hNP, smul_smul, hσ2, one_smul, ← two_smul ℂ P, smul_smul]
    norm_num
  · simp only [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      nσ_herm]
    simp [Complex.conj_ofReal]
  · ext i j; simp [Matrix.add_apply, Matrix.sub_apply]; ring
  · rw [← slotAct_mul, hNP, slotAct_smul_left]
  · simp only [P, slotAct_smul_left, slotAct_add_left, slotAct_one, hc, smul_smul, hσ2, one_smul]
    rw [← two_smul ℂ c, smul_smul]
    norm_num

/-! ### The two-slot family of §15 -/

/-- |s₁ s₂⟩ in the two-slot family of §15 (index 0 is σ_z = +1). -/
noncomputable def ket (s₁ s₂ : Fin 2) : (Fin 2 → Fin 2) → ℂ := Pi.single ![s₁, s₂] 1

theorem vec2_eq (x y z w : Fin 2) : (![x, y] : Fin 2 → Fin 2) = ![z, w] ↔ x = z ∧ y = w := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl
theorem upd2_0 (x y s : Fin 2) : Function.update (![x, y] : Fin 2 → Fin 2) 0 s = ![s, y] := by
  funext i; fin_cases i <;> simp
theorem upd2_1 (x y s : Fin 2) : Function.update (![x, y] : Fin 2 → Fin 2) 1 s = ![x, s] := by
  funext i; fin_cases i <;> simp
theorem ip_ket (a b c e : Fin 2) : ip (ket a b) (ket c e) = if a = c ∧ b = e then 1 else 0 := by
  simp only [ket, ip_single_single, vec2_eq]
theorem conj_mul_self_re (z : ℂ) : ((starRingEnd ℂ) z * z).re = Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
theorem slot0_ket (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2) :
    slotAct 0 M (ket x y) = M 0 x • ket 0 y + M 1 x • ket 1 y := by
  rw [ket, slotAct_single, Fin.sum_univ_two, upd2_0, upd2_0]; rfl
theorem slot1_ket (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2) :
    slotAct 1 M (ket x y) = M 0 y • ket x 0 + M 1 y • ket x 1 := by
  rw [ket, slotAct_single, Fin.sum_univ_two, upd2_1, upd2_1]; rfl

/-- AF-15-1 (AF L792–804), class A: (II.38) on the family c = α|+−⟩ + β|−+⟩ with n = e_z:
S₁ = (q/2)d e_z, S₂ = −(q/2)d e_z, d = |α|² − |β|², so J_w = 0 and the torque n × S₁ vanishes. -/
theorem AF_15_1 (q : ℝ) (α β : ℂ) (hn : Complex.normSq α + Complex.normSq β = 1) :
    Sread q 0 (α • ket 0 1 + β • ket 1 0) = ![0, 0, q / 2 * (Complex.normSq α - Complex.normSq β)] ∧
      Sread q 1 (α • ket 0 1 + β • ket 1 0) = ![0, 0, -(q / 2 * (Complex.normSq α - Complex.normSq β))] ∧
      Sread q 0 (α • ket 0 1 + β • ket 1 0) + Sread q 1 (α • ket 0 1 + β • ket 1 0) = 0 ∧
      crossProduct ![0, 0, 1] (Sread q 0 (α • ket 0 1 + β • ket 1 0)) = 0 := by
  have h0 : Sread q 0 (α • ket 0 1 + β • ket 1 0) = ![0, 0, q / 2 * (Complex.normSq α - Complex.normSq β)] := by
    funext k
    fin_cases k <;>
      simp [Sread, slotAct_add_right, slotAct_smul_right, slot0_ket, σv, ip_add_left, ip_add_right,
        ip_smul_left, ip_smul_right, ip_ket, conj_mul_self_re, ip_neg_right, neg_smul, one_smul,
        Complex.normSq_apply] <;>
      first | ring1 | (left; ring1) | simp
  have h1 : Sread q 1 (α • ket 0 1 + β • ket 1 0) = ![0, 0, -(q / 2 * (Complex.normSq α - Complex.normSq β))] := by
    funext k
    fin_cases k <;>
      simp [Sread, slotAct_add_right, slotAct_smul_right, slot1_ket, σv, ip_add_left, ip_add_right,
        ip_smul_left, ip_smul_right, ip_ket, conj_mul_self_re, ip_neg_right, neg_smul, one_smul,
        Complex.normSq_apply] <;>
      first | ring1 | (left; ring1) | simp
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [h0, h1]; funext k; fin_cases k <;> simp
  · rw [h0, cross_apply]; funext k; fin_cases k <;> simp

/-- AF-15-4, the class shares and the spectator, class A: for (II.37) the class shares of (II.22)
with n = e_z are w₊ = |α|², w₋ = |β|²; each outcome has total wave spin zero, so ΔJ_w = 0 and the
full recoil is ΔL = 0; and slot 1's readout changes (unless β = 0), so "Recoiling against only
slot 1 would miss the changed spectator spin". That the shares are probabilities is C-PHASE's
(AF-8-2, C-MD). -/
theorem AF_15_4_shares (q : ℝ) (α β : ℂ) (hn : Complex.normSq α + Complex.normSq β = 1) :
    (ip (α • ket 0 1 + β • ket 1 0) (slotAct 0 ((1 / 2 : ℂ) • (1 + nσ ![0, 0, 1])) (α • ket 0 1 + β • ket 1 0))).re
        = Complex.normSq α ∧
      (ip (α • ket 0 1 + β • ket 1 0) (slotAct 0 ((1 / 2 : ℂ) • (1 - nσ ![0, 0, 1])) (α • ket 0 1 + β • ket 1 0))).re
        = Complex.normSq β ∧
      Sread q 0 (ket 0 1) + Sread q 1 (ket 0 1) = 0 ∧ Sread q 0 (ket 1 0) + Sread q 1 (ket 1 0) = 0 ∧
      (Sread q 0 (ket 0 1) ≠ Sread q 0 (α • ket 0 1 + β • ket 1 0) ∨ Complex.normSq β = 0 ∨ q = 0) := by
  have hz : nσ ![0, 0, 1] = !![1, 0; 0, -1] := by rw [nσ_explicit]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    simp [slotAct_add_right, slotAct_smul_right, slot0_ket, ip_add_left, ip_add_right,
      ip_smul_left, ip_smul_right, ip_ket, conj_mul_self_re, Matrix.add_apply, Matrix.smul_apply,
      ip_neg_right]
    rw [Complex.normSq_apply]; ring
  · rw [hz]
    simp [slotAct_add_right, slotAct_smul_right, slot0_ket, ip_add_left, ip_add_right,
      ip_smul_left, ip_smul_right, ip_ket, conj_mul_self_re, Matrix.sub_apply, Matrix.smul_apply,
      ip_neg_right]
    rw [Complex.normSq_apply]; ring
  · funext k; fin_cases k <;> simp [Sread, slot0_ket, slot1_ket, σv, ip_add_left, ip_add_right,
      ip_smul_left, ip_smul_right, ip_ket, ip_neg_right, neg_smul, one_smul]
  · funext k; fin_cases k <;> simp [Sread, slot0_ket, slot1_ket, σv, ip_add_left, ip_add_right,
      ip_smul_left, ip_smul_right, ip_ket, ip_neg_right, neg_smul, one_smul]
  · by_cases hβ : Complex.normSq β = 0
    · exact Or.inr (Or.inl hβ)
    · by_cases hq : q = 0
      · exact Or.inr (Or.inr hq)
      · left
        intro h
        have hk : Sread q 0 (ket 0 1) = ![0, 0, q / 2 * (Complex.normSq 1 - Complex.normSq 0)] := by
          have := (AF_15_1 q 1 0 (by simp)).1
          simpa using this
        rw [hk, (AF_15_1 q α β hn).1] at h
        have h2 : q / 2 * (Complex.normSq 1 - Complex.normSq 0) =
            q / 2 * (Complex.normSq α - Complex.normSq β) := congrFun h 2
        rw [Complex.normSq_one, Complex.normSq_zero] at h2
        have h3 : q * Complex.normSq β = 0 := by linear_combination h2 + (q / 2) * hn
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact hq h4
        · exact hβ h4

/-! ## Stage 4: B claims of derivative and integral form -/

theorem ip_conj {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ip x y = (starRingEnd ℂ) (ip y x) := by
  simp [ip, map_sum, mul_comm]

theorem ip_herm_move {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) (x y : Fin m → ℂ) :
    ip (K *ᵥ x) y = ip x (K *ᵥ y) := by
  rw [ip_conj, ip_herm K hK x y, Complex.conj_conj]

theorem hasDerivAt_ip {ι : Type*} [Fintype ι] (b₁ b₂ : ℝ → ι → ℂ) (v₁ v₂ : ι → ℂ) (τ : ℝ)
    (h₁ : HasDerivAt b₁ v₁ τ) (h₂ : HasDerivAt b₂ v₂ τ) :
    HasDerivAt (fun s => ip (b₁ s) (b₂ s)) (ip v₁ (b₂ τ) + ip (b₁ τ) v₂) τ := by
  have h₁' := hasDerivAt_pi.mp h₁
  have h₂' := hasDerivAt_pi.mp h₂
  have h : HasDerivAt (fun s => ∑ a, star (b₁ s a) * b₂ s a)
      (∑ a, (star (v₁ a) * b₂ τ a + star (b₁ τ a) * v₂ a)) τ :=
    HasDerivAt.fun_sum fun a _ => ((h₁' a).star).mul (h₂' a)
  convert h using 1 <;> simp only [ip, Finset.sum_add_distrib, RCLike.star_def]

theorem hasDerivAt_mulVec {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (b : ℝ → Fin m → ℂ) (v : Fin m → ℂ)
    (τ : ℝ) (h : HasDerivAt b v τ) : HasDerivAt (fun s => K *ᵥ b s) (K *ᵥ v) τ := by
  rw [hasDerivAt_pi]
  intro a
  have h' := hasDerivAt_pi.mp h
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun c _ => (h' c).const_mul (K a c)

/-- AF-6-1 (AF L237–247; RT AF L907), class B: for a constant Hermitian K and solutions of
ḃ = −iKb (5): d/dτ(b†b) = 0, d/dτ(b†Kb) = 0 (24), and d/dτ(b₁†Kb₂) = 0 (25). -/
theorem AF_6_1 {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) (b₁ b₂ : ℝ → Fin m → ℂ)
    (h₁ : ∀ τ, HasDerivAt b₁ (-Complex.I • (K *ᵥ b₁ τ)) τ)
    (h₂ : ∀ τ, HasDerivAt b₂ (-Complex.I • (K *ᵥ b₂ τ)) τ) (τ : ℝ) :
    HasDerivAt (fun s => ip (b₁ s) (b₁ s)) 0 τ ∧ HasDerivAt (fun s => Hw K (b₁ s)) 0 τ ∧
      HasDerivAt (fun s => ip (b₁ s) (K *ᵥ b₂ s)) 0 τ := by
  refine ⟨?_, ?_, ?_⟩
  · refine (hasDerivAt_ip b₁ b₁ _ _ τ (h₁ τ) (h₁ τ)).congr_deriv ?_
    rw [ip_smul_left, ip_smul_right, ip_herm_move K hK, Complex.conj_neg_I]; ring
  · refine (hasDerivAt_ip b₁ (fun s => K *ᵥ b₁ s) _ _ τ (h₁ τ)
      (hasDerivAt_mulVec K b₁ _ τ (h₁ τ))).congr_deriv ?_
    rw [Matrix.mulVec_smul, ip_smul_left, ip_smul_right, ip_herm_move K hK (b₁ τ), Complex.conj_neg_I]
    ring
  · refine (hasDerivAt_ip b₁ (fun s => K *ᵥ b₂ s) _ _ τ (h₁ τ)
      (hasDerivAt_mulVec K b₂ _ τ (h₂ τ))).congr_deriv ?_
    rw [Matrix.mulVec_smul, ip_smul_left, ip_smul_right, ip_herm_move K hK (b₁ τ), Complex.conj_neg_I]
    ring

/-- AF-13-1 (AF L638–657), class B, (II.20): from |n·S₁| ≤ q/2 (a bound that holds for any joint
state, AF-12-3), 4Γq ≤ W = Γ((9/2)q + n·S₁) ≤ 5Γq (P-AF-C1: W is C-TRIG's rate). -/
theorem AF_13_1_bound (Γc q nS : ℝ) (hΓ : 0 < Γc) (h : |nS| ≤ q / 2) :
    4 * Γc * q ≤ Γc * (9 / 2 * q + nS) ∧ Γc * (9 / 2 * q + nS) ≤ 5 * Γc * q := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor <;> nlinarith

/-- AF-13-1, (II.21), class B: for continuous W with values in [4Γq, 5Γq], the first τ* with
∫₀^{τ*}W = s* exists, and s*/(5Γq) ≤ τ* ≤ s*/(4Γq) ("the retained C-TRIG choice, not a new universal
time quantum"). -/
theorem AF_13_1 (Γc q ss : ℝ) (hΓ : 0 < Γc) (hq : 0 < q) (hs : 0 < ss) (W : ℝ → ℝ) (hW : Continuous W)
    (hb : ∀ τ, 4 * Γc * q ≤ W τ ∧ W τ ≤ 5 * Γc * q) :
    ∃ τs, 0 < τs ∧ ∫ τ in (0 : ℝ)..τs, W τ = ss ∧ (∀ τ ∈ Ico 0 τs, ∫ s in (0 : ℝ)..τ, W s < ss) ∧
      ss / (5 * Γc * q) ≤ τs ∧ τs ≤ ss / (4 * Γc * q) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable W volume a b := fun a b => hW.intervalIntegrable a b
  set F := fun t => ∫ s in (0 : ℝ)..t, W s with hF
  have hFc : Continuous F := intervalIntegral.continuous_primitive hint 0
  have hdiff : ∀ a b, a ≤ b → 4 * Γc * q * (b - a) ≤ F b - F a ∧ F b - F a ≤ 5 * Γc * q * (b - a) := by
    intro a b hab
    have e : F b - F a = ∫ s in a..b, W s := by
      simp only [hF]; rw [intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)]
    rw [e]
    constructor
    · have := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := 4 * Γc * q))
        (hint a b) (fun x _ => (hb x).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := intervalIntegral.integral_mono_on hab (hint a b)
        (intervalIntegrable_const (c := 5 * Γc * q)) (fun x _ => (hb x).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
  have hF0 : F 0 = 0 := by simp [hF]
  have hk : 0 < 4 * Γc * q := by positivity
  set T₁ := ss / (4 * Γc * q) with hT₁
  have hT₁pos : 0 < T₁ := by positivity
  have hFT : ss ≤ F T₁ := by
    have := (hdiff 0 T₁ hT₁pos.le).1
    rw [hF0, sub_zero, sub_zero] at this
    have e : 4 * Γc * q * T₁ = ss := by rw [hT₁]; field_simp
    linarith
  obtain ⟨τs, ⟨hτ0, hτ1⟩, hFτ⟩ := intermediate_value_Icc hT₁pos.le hFc.continuousOn
    ⟨by rw [hF0]; exact hs.le, hFT⟩
  have hτpos : 0 < τs := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, hF0] at hFτ; linarith
  refine ⟨τs, hτpos, hFτ, fun τ hτ => ?_, ?_, hτ1⟩
  · have := (hdiff τ τs hτ.2.le).1
    have hpos : 0 < 4 * Γc * q * (τs - τ) := mul_pos hk (by linarith [hτ.2])
    show F τ < ss
    linarith
  · have := (hdiff 0 τs hτ0).2
    rw [hF0, sub_zero, sub_zero, hFτ] at this
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- AF-13-1, the threshold in the comparison time, class B: with dτ = η dT (τ(0) = 0) the same action
threshold reads ∫W_ref dT = s* with W_ref = ηW: ∫₀^T ηW(τ(s))ds = ∫₀^{τ(T)}W. -/
theorem AF_13_1_clock (W η τf : ℝ → ℝ) (hη : Continuous η) (hpos : ∀ T, 0 < η T)
    (hτ : ∀ T, HasDerivAt τf (η T) T) (hτ0 : τf 0 = 0) (hW : Continuous W) (T : ℝ) :
    ∫ s in (0 : ℝ)..T, η s * W (τf s) = ∫ τ in (0 : ℝ)..τf T, W τ := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := T) (f := τf) (f' := η) (g := W)
    (fun x _ => hτ x) hη.continuousOn hW
  rw [hτ0] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp [Function.comp, mul_comm]

/-- AF-14-7 (AF L764), class B, first part: an isolated source at rest with a radial N about X has
zero net self-force in (II.16): ∫p_σ(x − X)∇N d³x = 0 (by the reflection x ↦ 2X − x). It uses
(II.16) as stated, whose derivation is C-MD (AF-12-5); the integrability hypothesis is not needed. -/
theorem AF_14_7 (σ : ℝ) (hσ : 0 < σ) (X : E3) (N : E3 → ℝ) (hN : ContDiff ℝ 1 N)
    (hrad : ∀ x y : E3, ‖x - X‖ = ‖y - X‖ → N x = N y)
    (hint : Integrable (fun x => pσ σ (x - X) * ‖fderiv ℝ N x‖)) :
    ∫ x, pσ σ (x - X) • gradient N x = 0 := by
  have hsym : (fun y => N ((X + X) - y)) = N := by
    funext y; exact hrad _ _ (by rw [show X + X - y - X = -(y - X) by abel, norm_neg])
  have hgrad : ∀ x, gradient N ((X + X) - x) = -gradient N x := by
    intro x
    have hd : HasFDerivAt (fun y => N ((X + X) - y))
        ((fderiv ℝ N ((X + X) - x)).comp (-ContinuousLinearMap.id ℝ E3)) x := by
      have h1 : HasFDerivAt (fun y : E3 => (X + X) - y) (-ContinuousLinearMap.id ℝ E3) x := by
        simpa using (hasFDerivAt_id x).const_sub (X + X)
      exact ((hN.differentiable (by norm_num) _).hasFDerivAt).comp x h1
    rw [hsym] at hd
    have hfd : fderiv ℝ N x = -(fderiv ℝ N ((X + X) - x)) := by
      rw [hd.fderiv]; ext v; simp
    simp only [gradient, hfd, map_neg, neg_neg]
  have hp : ∀ x, pσ σ (((X + X) - x) - X) = pσ σ (x - X) := by
    intro x; simp only [pσ]; rw [show X + X - x - X = -(x - X) by abel, norm_neg]
  have h := integral_sub_left_eq_self (fun x => pσ σ (x - X) • gradient N x) (volume : Measure E3) (X + X)
  simp only [hp, hgrad, smul_neg, integral_neg] at h
  have : (2 : ℝ) • ∫ x, pσ σ (x - X) • gradient N x = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; simp
  simpa using this

/-- AF-14-7, the clock bounds, class B: with u_min ≤ u ≤ 1 (from (II.33), AF_14_5, conditional on
AF-14-3), the collective clock factor η = N̄ = ∫p_σu² satisfies u_min² ≤ N̄ ≤ 1, so the trigger at
the internal time τ* occurs at T* = τ*/N̄ ∈ [τ*, τ*/u_min²], a finite comparison time. -/
theorem AF_14_7_clock (σ umin τs : ℝ) (hσ : 0 < σ) (X : E3) (u : E3 → ℝ) (hu : Continuous u)
    (hlow : ∀ x, umin ≤ u x) (hup : ∀ x, u x ≤ 1) (hmin : 0 < umin) (hτ : 0 < τs) :
    umin ^ 2 ≤ ∫ x, pσ σ (x - X) * u x ^ 2 ∧ ∫ x, pσ σ (x - X) * u x ^ 2 ≤ 1 ∧
      τs ≤ τs / ∫ x, pσ σ (x - X) * u x ^ 2 ∧ τs / ∫ x, pσ σ (x - X) * u x ^ 2 ≤ τs / umin ^ 2 := by
  have h1 : ∫ x, pσ σ x = 1 := AF_14_1 σ hσ
  have hpi : Integrable (pσ σ) := Integrable.of_integral_ne_zero (by rw [h1]; norm_num)
  have hpiX : Integrable (fun x => pσ σ (x - X)) := hpi.comp_sub_right X
  have h1X : ∫ x, pσ σ (x - X) = 1 := by rw [integral_sub_right_eq_self (fun x => pσ σ x) X, h1]
  have hp0 : ∀ x, 0 ≤ pσ σ x := fun x => by unfold pσ; positivity
  have hint : Integrable (fun x => pσ σ (x - X) * u x ^ 2) := by
    refine hpiX.mul_bdd (c := 1) (hu.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have h0 : 0 ≤ u x := le_trans hmin.le (hlow x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hup x]
  have hlo : umin ^ 2 ≤ ∫ x, pσ σ (x - X) * u x ^ 2 := by
    calc umin ^ 2 = ∫ x, pσ σ (x - X) * umin ^ 2 := by rw [integral_mul_const, h1X, one_mul]
      _ ≤ ∫ x, pσ σ (x - X) * u x ^ 2 := by
        refine integral_mono (hpiX.mul_const _) hint fun x => ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin.le (hlow x) 2) (hp0 _)
  have hhi : ∫ x, pσ σ (x - X) * u x ^ 2 ≤ 1 := by
    calc ∫ x, pσ σ (x - X) * u x ^ 2 ≤ ∫ x, pσ σ (x - X) * 1 := by
          refine integral_mono hint (hpiX.mul_const _) fun x => ?_
          have h0 : 0 ≤ u x := le_trans hmin.le (hlow x)
          exact mul_le_mul_of_nonneg_left (by nlinarith [hup x]) (hp0 _)
      _ = 1 := by rw [integral_mul_const, h1X, one_mul]
  have hηpos : 0 < ∫ x, pσ σ (x - X) * u x ^ 2 := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [le_div_iff₀ hηpos]; nlinarith
  · exact div_le_div_of_nonneg_left hτ.le (by positivity) hlo

/-- The statement of AF-7-2 (AF L290–314, class B): uniqueness of the positive FG1 solution in the
class `FG1Geom.Solution`. Not completed in this run; its goal is in `Gemini.B.Targets`. The claims
below that use it are certified conditional on it, by name (prompt 2, Certification). -/
def AF_7_2_stmt : Prop := ∀ (κ : ℝ), 0 < κ → ∀ (e : E3 → ℝ), Continuous e → (∀ x, 0 ≤ e x) →
  ∀ S₁ S₂ : FG1Geom.Solution κ e, S₁.u = S₂.u

theorem eSrc_cont {nA : ℕ} (cl σ : ℝ) (E : Fin nA → ℝ) (X P : Fin nA → E3) : Continuous (eSrc cl σ E X P) := by
  unfold eSrc pσ; fun_prop

theorem eSrc_nonneg {nA : ℕ} (cl σ : ℝ) (E : Fin nA → ℝ) (X P : Fin nA → E3) (x : E3) :
    0 ≤ eSrc cl σ E X P x := by
  unfold eSrc pσ
  exact Finset.sum_nonneg fun A _ => by positivity

/-- AF-7-3 (AF L317–320), class A, conditional on AF-7-2 (`h72`): equal complete E_A, X_A, P_A
give the same source (31) and therefore the same FG1 geometry (P-AF-FG1). -/
theorem AF_7_3 (h72 : AF_7_2_stmt) {nA : ℕ} (κ cl σ : ℝ) (hκ : 0 < κ) (hσ : 0 < σ) (E E' : Fin nA → ℝ)
    (X X' P P' : Fin nA → E3) (hE : E = E') (hX : X = X') (hP : P = P')
    (S : FG1Geom.Solution κ (eSrc cl σ E X P)) (S' : FG1Geom.Solution κ (eSrc cl σ E' X' P')) :
    S.u = S'.u := by
  subst hE hX hP
  exact h72 κ hκ _ (eSrc_cont cl σ E X P) (eSrc_nonneg cl σ E X P) S S'

/-- AF-8-5 (AF L392; RT AF L735, L1127), class A, conditional on AF-7-2 (`h72`): an event that
preserves each composite's E_A, X_A, P_A preserves (31) pointwise, so its FG1 geometry and N = u²
are unchanged (E.12). -/
theorem AF_8_5 (h72 : AF_7_2_stmt) {nA : ℕ} (κ cl σ : ℝ) (hκ : 0 < κ) (hσ : 0 < σ) (Em Ep : Fin nA → ℝ)
    (Xm Xp Pm Pp : Fin nA → E3) (hE : Ep = Em) (hX : Xp = Xm) (hP : Pp = Pm)
    (Sm : FG1Geom.Solution κ (eSrc cl σ Em Xm Pm)) (Sp : FG1Geom.Solution κ (eSrc cl σ Ep Xp Pp)) :
    eSrc cl σ Ep Xp Pp = eSrc cl σ Em Xm Pm ∧ (fun x => Sp.u x ^ 2) = fun x => Sm.u x ^ 2 := by
  subst hE hX hP
  refine ⟨rfl, ?_⟩
  rw [h72 κ hκ _ (eSrc_cont cl σ Ep Xp Pp) (eSrc_nonneg cl σ Ep Xp Pp) Sp Sm]

/-- AF-15-2 (AF L807–810), class B: (II.39) solves i dc/dτ = Kc with K = ΩI − (Γ/2)σ_z^(1) and the
initial data (II.37); the same linear generator acts on every state of the family (P-AF-C1). -/
theorem AF_15_2 (Ω Γc : ℝ) (α β : ℂ) (τ : ℝ) :
    let c := fun s : ℝ => (Complex.exp (-Complex.I * Ω * s) * (α * Complex.exp (Complex.I * Γc * s / 2))) • ket 0 1
      + (Complex.exp (-Complex.I * Ω * s) * (β * Complex.exp (-Complex.I * Γc * s / 2))) • ket 1 0
    HasDerivAt c (-Complex.I • KR Ω Γc 0 ![0, 0, 1] (c τ)) τ ∧ c 0 = α • ket 0 1 + β • ket 1 0 := by
  intro c
  have hz : nσ ![0, 0, 1] = !![1, 0; 0, -1] := by
    rw [nσ_explicit]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 τ := (hasDerivAt_id' τ).ofReal_comp
  have e1 : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * Ω * s))
      (Complex.exp (-Complex.I * Ω * τ) * (-Complex.I * Ω * 1)) τ := (hs.const_mul _).cexp
  have e2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * Γc * s / 2))
      (Complex.exp (Complex.I * Γc * τ / 2) * (Complex.I * Γc * 1 / 2)) τ := ((hs.const_mul _).div_const 2).cexp
  have e3 : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * Γc * s / 2))
      (Complex.exp (-Complex.I * Γc * τ / 2) * (-Complex.I * Γc * 1 / 2)) τ := ((hs.const_mul _).div_const 2).cexp
  have f1 := e1.mul (e2.const_mul α)
  have f2 := e1.mul (e3.const_mul β)
  refine ⟨((f1.smul_const (ket 0 1)).add (f2.smul_const (ket 1 0))).congr_deriv ?_, ?_⟩
  · funext a
    simp only [c, KR, hz, slotAct_add_right, slotAct_smul_right, slot0_ket, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simp
    ring
  · simp [c]

end GUT.Coverage

#print axioms GUT.Coverage.ip_add_left
#print axioms GUT.Coverage.ip_add_right
#print axioms GUT.Coverage.ip_sub_right
#print axioms GUT.Coverage.ip_smul_left
#print axioms GUT.Coverage.ip_smul_right
#print axioms GUT.Coverage.ip_zero_right
#print axioms GUT.Coverage.ip_neg_right
#print axioms GUT.Coverage.ip_self
#print axioms GUT.Coverage.ip_single_left
#print axioms GUT.Coverage.ip_single_single
#print axioms GUT.Coverage.vec3_eq
#print axioms GUT.Coverage.slotAct_add_left
#print axioms GUT.Coverage.slotAct_smul_left
#print axioms GUT.Coverage.slotAct_sub_left
#print axioms GUT.Coverage.slotAct_sum_left
#print axioms GUT.Coverage.slotAct_add_right
#print axioms GUT.Coverage.slotAct_smul_right
#print axioms GUT.Coverage.slotAct_one
#print axioms GUT.Coverage.ip_sum_right
#print axioms GUT.Coverage.vec2_eq
#print axioms GUT.Coverage.upd2_0
#print axioms GUT.Coverage.upd2_1
#print axioms GUT.Coverage.ip_ket
#print axioms GUT.Coverage.conj_mul_self_re
#print axioms GUT.Coverage.slot0_ket
#print axioms GUT.Coverage.slot1_ket
#print axioms GUT.Coverage.ip_conj
#print axioms GUT.Coverage.eSrc_cont
#print axioms GUT.Coverage.eSrc_nonneg
#print axioms GUT.Coverage.ip_herm
#print axioms GUT.Coverage.Hw_line
#print axioms GUT.Coverage.deriv_Hw_line
#print axioms GUT.Coverage.AF_2_2
#print axioms GUT.Coverage.AF_4_1
#print axioms GUT.Coverage.AF_4_3
#print axioms GUT.Coverage.AF_4_4
#print axioms GUT.Coverage.AF_5_1
#print axioms GUT.Coverage.AF_5_1_entangling
#print axioms GUT.Coverage.AF_7_3_totals
#print axioms GUT.Coverage.ip_two
#print axioms GUT.Coverage.AF_7_4
#print axioms GUT.Coverage.AF_7_4_diag
#print axioms GUT.Coverage.AF_7_5
#print axioms GUT.Coverage.AF_7_7
#print axioms GUT.Coverage.AF_7_7_eq39
#print axioms GUT.Coverage.AF_8_1
#print axioms GUT.Coverage.AF_8_4
#print axioms GUT.Coverage.AF_11_4
#print axioms GUT.Coverage.AF_12_2
#print axioms GUT.Coverage.AF_12_6
#print axioms GUT.Coverage.AF_12_7
#print axioms GUT.Coverage.AF_12_9
#print axioms GUT.Coverage.AF_12_10
#print axioms GUT.Coverage.AF_13_3
#print axioms GUT.Coverage.dot_le_sqrt
#print axioms GUT.Coverage.AF_13_4
#print axioms GUT.Coverage.AF_15_3
#print axioms GUT.Coverage.AF_15_4
#print axioms GUT.Coverage.AF_15_5
#print axioms GUT.Coverage.AF_15_5_half
#print axioms GUT.Coverage.AF_14_1
#print axioms GUT.Coverage.lap3_lincomb
#print axioms GUT.Coverage.AF_12_10_pde
#print axioms GUT.Coverage.c22_normSq
#print axioms GUT.Coverage.AF_5_4
#print axioms GUT.Coverage.AF_8_3
#print axioms GUT.Coverage.AF_4_2
#print axioms GUT.Coverage.AF_12_8
#print axioms GUT.Coverage.AF_3_3_linear
#print axioms GUT.Coverage.AF_3_3_compose
#print axioms GUT.Coverage.AF_15_6
#print axioms GUT.Coverage.slotAct_mul
#print axioms GUT.Coverage.slotAct_single
#print axioms GUT.Coverage.AF_11_1
#print axioms GUT.Coverage.AF_11_1_two
#print axioms GUT.Coverage.AF_11_3
#print axioms GUT.Coverage.nσ_explicit
#print axioms GUT.Coverage.nσ_sq
#print axioms GUT.Coverage.nσ_herm
#print axioms GUT.Coverage.AF_13_2
#print axioms GUT.Coverage.AF_15_1
#print axioms GUT.Coverage.AF_15_4_shares
#print axioms GUT.Coverage.ip_herm_move
#print axioms GUT.Coverage.hasDerivAt_ip
#print axioms GUT.Coverage.hasDerivAt_mulVec
#print axioms GUT.Coverage.AF_6_1
#print axioms GUT.Coverage.AF_13_1_bound
#print axioms GUT.Coverage.AF_13_1
#print axioms GUT.Coverage.AF_13_1_clock
#print axioms GUT.Coverage.AF_14_7
#print axioms GUT.Coverage.AF_14_7_clock
#print axioms GUT.Coverage.AF_7_3
#print axioms GUT.Coverage.AF_8_5
#print axioms GUT.Coverage.AF_15_2
