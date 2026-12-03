import Gemini.A.WorkIntegral
import Gemini.A.Numbers

/-!
# Gemini · A · WorkIntegralNum: the worked numbers of Curved Space V3 (contract D.2)

Certified module. Each claim is the conjunction of the generated checks of `Gemini.A.Numbers`
(printed values `v_…` and tolerances `t_…` read from the source by
`reports/scripts/gen_numbers.py`), with the exact identities that relate the claim's own
expressions to the generated ones. A numerical check is a check, not a proof over a general
domain (prompt 2, item 5). Difference from the contract's signatures: the printed numbers are
the generated constants `Numbers.v_…`, `Numbers.t_…` instead of literals typed into the
statement (msg_810, "never by hand"); their values are in the docstrings of `Gemini.A.Numbers`.
-/

open Real Filter Topology Set

set_option linter.unusedVariables false

namespace GUT.WorkIntegral
open Numbers

/-- CS-6-7 (CS L224–260), class B, the falling energy account at L = 1000, r₀ = 2000,
e = f(r₀) = 1/√2, f = √(1 − 1000/r) (CS-6-3), γ = e/f, f(γ − 1) = e − f (P-CS-M2, UNTRACED):
the printed values of the table (r = 2000, 1500, 1100, 1010), the identity f(γ − 1) = e − f
at every r > L, and ∫ g dℓ/c² = ln(e/f(1100)) = 0.852374 with its exponential 2.34521. -/
theorem CS_6_7 :
    let f : ℝ → ℝ := fun r => Real.sqrt (1 - 1000 / r)
    let e := f 2000
    |e - v_CS_6_7_e| < t_CS_6_7_e ∧
    |f 1500 - v_CS_6_7_f1500| < t_CS_6_7_f1500 ∧ |e / f 1500 - v_CS_6_7_g1500| < t_CS_6_7_g1500 ∧
    |f 1500 * (e / f 1500 - 1) - v_CS_6_7_k1500| < t_CS_6_7_k1500 ∧
    |f 1100 - v_CS_6_7_f1100| < t_CS_6_7_f1100 ∧ |e / f 1100 - v_CS_6_7_g1100| < t_CS_6_7_g1100 ∧
    |f 1100 * (e / f 1100 - 1) - v_CS_6_7_k1100| < t_CS_6_7_k1100 ∧
    |f 1010 - v_CS_6_7_f1010| < t_CS_6_7_f1010 ∧ |e / f 1010 - v_CS_6_7_g1010| < t_CS_6_7_g1010 ∧
    |f 1010 * (e / f 1010 - 1) - v_CS_6_7_k1010| < t_CS_6_7_k1010 ∧
    (∀ r, 1000 < r → f r * (e / f r - 1) = e - f r) ∧
    |Real.log (e / f 1100) - v_CS_6_7_log| < t_CS_6_7_log ∧
    |e / f 1100 - v_CS_6_7_exp| < t_CS_6_7_exp := by
  intro f e
  have hf : ∀ r : ℝ, 1000 < r → 0 < f r := fun r hr =>
    Real.sqrt_pos.2 (Lemmas.one_sub_div_pos (by norm_num) hr)
  have hk : ∀ r : ℝ, 1000 < r → f r * (e / f r - 1) = e - f r := fun r hr => by
    have := (hf r hr).ne'; field_simp
  have hg : ∀ r : ℝ, e / f r = Real.sqrt ((1 - 1000 / 2000) / (1 - 1000 / r)) := fun r => by
    simp only [e, f]; rw [Real.sqrt_div (by norm_num)]
  have g1500 : e / f 1500 = Real.sqrt (3 / 2) := by rw [hg]; norm_num
  have g1100 : e / f 1100 = Real.sqrt (11 / 2) := by rw [hg]; norm_num
  have g1010 : e / f 1010 = Real.sqrt (101 / 2) := by rw [hg]; norm_num
  refine ⟨CS_6_7_e, CS_6_7_f1500, by rw [g1500]; exact CS_6_7_g1500,
    by rw [hk 1500 (by norm_num)]; exact CS_6_7_k1500, CS_6_7_f1100,
    by rw [g1100]; exact CS_6_7_g1100, by rw [hk 1100 (by norm_num)]; exact CS_6_7_k1100,
    CS_6_7_f1010, by rw [g1010]; exact CS_6_7_g1010, by rw [hk 1010 (by norm_num)]; exact CS_6_7_k1010,
    hk, ?_, by rw [g1100]; exact CS_6_7_exp⟩
  rw [g1100, Real.log_sqrt (by norm_num)]
  exact CS_6_7_log

/-- CS-7-4 (CS L286–297), class A: the components of CS-7-2 (C_r = −L/r³, C_θ = L/(2r³),
K_rθ = −L/(2r³), K_θφ = L/r³) and the invariant 12L²/r⁶ at L = 1000, r = 2000, exact. (The
contract's signature lists four of the five printed rows; K_rθ = −6.25×10⁻⁸ is added.) -/
theorem CS_7_4 :
    -(1000 : ℝ) / 2000 ^ 3 = v_CS_7_4_Cr ∧ (1000 : ℝ) / (2 * 2000 ^ 3) = v_CS_7_4_Cth ∧
    -(1000 : ℝ) / (2 * 2000 ^ 3) = v_CS_7_4_Krth ∧ (1000 : ℝ) / 2000 ^ 3 = v_CS_7_4_Kthph ∧
    12 * (1000 : ℝ) ^ 2 / 2000 ^ 6 = v_CS_7_4_K :=
  ⟨CS_7_4_Cr, CS_7_4_Cth, CS_7_4_Krth, CS_7_4_Kthph, CS_7_4_K⟩

/-- x* = 10000√1000/(√1000 + √500) = 10000(2 − √2). -/
theorem xs_eq :
    10000 * Real.sqrt 1000 / (Real.sqrt 1000 + Real.sqrt 500) = 10000 * (2 - Real.sqrt 2) := by
  have h500 : 0 < Real.sqrt 500 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h1000 : Real.sqrt 1000 = Real.sqrt 2 * Real.sqrt 500 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h1000, div_eq_iff (by positivity)]
  nlinarith [h2]

/-- CS-8-4 (CS L317–342), class A, the prescribed-count example of P-CS-M5 (UNTRACED):
L₁ = 1000 at x = 0, L₂ = 500 at x = 10000, F = 1 − L₁/x − L₂/(10000 − x) on the axis: the
printed rows at x = 4000, x* and 8000, and x* = 10000√1000/(√1000 + √500) is the unique point of
(0, 10000) where ∂ₓF = 0 (the two terms L₁/x², L₂/(10000 − x)² balance). -/
theorem CS_8_4 :
    let F : ℝ → ℝ := fun x => 1 - 1000 / x - 500 / (10000 - x)
    let xs : ℝ := 10000 * Real.sqrt 1000 / (Real.sqrt 1000 + Real.sqrt 500)
    F 4000 = 2 / 3 ∧ |(1000 : ℝ) / 4000 - v_CS_8_4_a4000| < t_CS_8_4_a4000 ∧
    |(500 : ℝ) / (10000 - 4000) - v_CS_8_4_b4000| < t_CS_8_4_b4000 ∧
    |F 4000 - v_CS_8_4_F4000| < t_CS_8_4_F4000 ∧
    |Real.sqrt (F 4000) - v_CS_8_4_f4000| < t_CS_8_4_f4000 ∧
    |xs - v_CS_8_4_xs| < t_CS_8_4_xs ∧ |1000 / xs - v_CS_8_4_axs| < t_CS_8_4_axs ∧
    |500 / (10000 - xs) - v_CS_8_4_bxs| < t_CS_8_4_bxs ∧ |F xs - v_CS_8_4_Fxs| < t_CS_8_4_Fxs ∧
    |Real.sqrt (F xs) - v_CS_8_4_fxs| < t_CS_8_4_fxs ∧
    F 8000 = 5 / 8 ∧ |(1000 : ℝ) / 8000 - v_CS_8_4_a8000| < t_CS_8_4_a8000 ∧
    |(500 : ℝ) / (10000 - 8000) - v_CS_8_4_b8000| < t_CS_8_4_b8000 ∧
    |F 8000 - v_CS_8_4_F8000| < t_CS_8_4_F8000 ∧
    |Real.sqrt (F 8000) - v_CS_8_4_f8000| < t_CS_8_4_f8000 ∧
    ∀ x, 0 < x → x < 10000 → (1000 / x ^ 2 = 500 / (10000 - x) ^ 2 ↔ x = xs) := by
  intro F xs
  have hxs : xs = 10000 * (2 - Real.sqrt 2) := xs_eq
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := Lemmas.sqrt_bounds (x := (2 : ℝ)) (lo := 14142135 / 10000000) (hi := 14142136 / 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < 2 - Real.sqrt 2 := by linarith [hs.2]
  have hpos' : 0 < Real.sqrt 2 - 1 := by linarith [hs.1]
  have ha : 1000 / xs = 1 / 10 + Real.sqrt 2 / 20 := by
    rw [hxs, div_eq_iff (by positivity)]; nlinarith [h2]
  have hb : 500 / (10000 - xs) = 1 / 20 + Real.sqrt 2 / 20 := by
    rw [hxs, show (10000 : ℝ) - 10000 * (2 - Real.sqrt 2) = 10000 * (Real.sqrt 2 - 1) by ring,
      div_eq_iff (by positivity)]
    nlinarith [h2]
  have hF : F xs = 17 / 20 - Real.sqrt 2 / 10 := by
    show 1 - 1000 / xs - 500 / (10000 - xs) = _
    rw [ha, hb]; ring
  have F4000 : F 4000 = 2 / 3 := by norm_num [F]
  have F8000 : F 8000 = 5 / 8 := by norm_num [F]
  refine ⟨F4000, CS_8_4_a4000, CS_8_4_b4000, CS_8_4_F4000,
    by rw [F4000]; exact CS_8_4_f4000, by rw [hxs]; exact CS_8_4_xs, by rw [ha]; exact CS_8_4_axs,
    by rw [hb]; exact CS_8_4_bxs, by rw [hF]; exact CS_8_4_Fxs, ?_, F8000, CS_8_4_a8000,
    CS_8_4_b8000, CS_8_4_F8000, by rw [F8000]; exact CS_8_4_f8000, ?_⟩
  · -- the nested root √((17 − 2√2)/20), from the bounds on √2
    rw [hF]
    unfold v_CS_8_4_fxs t_CS_8_4_fxs
    have hlo : (8417706 / 10000000 : ℝ) < Real.sqrt (17 / 20 - Real.sqrt 2 / 10) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith [hs.2]
    have hhi : Real.sqrt (17 / 20 - Real.sqrt 2 / 10) < 8417714 / 10000000 := by
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith [hs.1]
    rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · intro x hx0 hx1
    have hx1' : 0 < 10000 - x := by linarith
    have hs0 : 0 < Real.sqrt 2 := by linarith [hs.1]
    rw [hxs]
    constructor
    · intro h
      have h' : 2 * (10000 - x) ^ 2 = x ^ 2 := by
        field_simp at h; linarith
      have hsq : (Real.sqrt 2 * (10000 - x)) ^ 2 = x ^ 2 := by rw [mul_pow, h2]; linarith
      have hlin : Real.sqrt 2 * (10000 - x) = x :=
        (pow_left_inj₀ (by positivity) hx0.le two_ne_zero).1 hsq
      nlinarith [h2]
    · intro h
      have hlin : Real.sqrt 2 * (10000 - x) = x := by rw [h]; nlinarith [h2]
      have : 2 * (10000 - x) ^ 2 = x ^ 2 := by
        have := congrArg (· ^ 2) hlin; simp only [mul_pow, h2] at this; linarith
      field_simp; linarith

/-- x^{3/2} = x√x for x ≥ 0. -/
theorem rpow_three_halves (x : ℝ) (hx : 0 < x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- CS-9.1-4 (CS L387–390), class B (P-CS-PG): ΔT = Δτ = ∫ √(r/L) dr/c from 1.5L to 50L
= (2L/(3c))(50^{3/2} − 1.5^{3/2}), and the coefficient 234.477515524 (printed). -/
theorem CS_9_1_4 (L c : ℝ) (hL : 0 < L) (hc : 0 < c) :
    ∫ r in (3 * L / 2)..(50 * L), Real.sqrt (r / L) / c
      = 2 * L / (3 * c) * ((50 : ℝ) ^ ((3 : ℝ) / 2) - (3 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ∧
    |(2 : ℝ) / 3 * ((50 : ℝ) ^ ((3 : ℝ) / 2) - (3 / 2 : ℝ) ^ ((3 : ℝ) / 2)) - v_CS_9_1_4_n|
      < t_CS_9_1_4_n := by
  refine ⟨CS_9_1_4_integral L c hL hc, ?_⟩
  have h50 : Real.sqrt 50 = 5 * Real.sqrt 2 := by
    rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [rpow_three_halves 50 (by norm_num), rpow_three_halves (3 / 2) (by norm_num), h50]
  have := CS_9_1_4_n
  convert this using 3
  ring

/-- CS-9.3-3 (CS L454–476), class A, under P-CS-SHELL: with y = 2Gm₀/(c²R), f(R) = 1 − y/2,
L/R = 1 − (1 − y/2)², 𝓜/m₀ = 1 − y/4 at the printed y = 0.5, 1, 1.5, 2, exact. -/
theorem CS_9_3_3 :
    (1 - (1 / 2 : ℝ) / 2 = v_CS_9_3_3_f0_5 ∧ 1 - (1 - (1 / 2 : ℝ) / 2) ^ 2 = v_CS_9_3_3_L0_5 ∧
      1 - (1 / 2 : ℝ) / 4 = v_CS_9_3_3_M0_5) ∧
    (1 - (1 : ℝ) / 2 = v_CS_9_3_3_f1 ∧ 1 - (1 - (1 : ℝ) / 2) ^ 2 = v_CS_9_3_3_L1 ∧
      1 - (1 : ℝ) / 4 = v_CS_9_3_3_M1) ∧
    (1 - (3 / 2 : ℝ) / 2 = v_CS_9_3_3_f1_5 ∧ 1 - (1 - (3 / 2 : ℝ) / 2) ^ 2 = v_CS_9_3_3_L1_5 ∧
      1 - (3 / 2 : ℝ) / 4 = v_CS_9_3_3_M1_5) ∧
    (1 - (2 : ℝ) / 2 = v_CS_9_3_3_f2 ∧ 1 - (1 - (2 : ℝ) / 2) ^ 2 = v_CS_9_3_3_L2 ∧
      1 - (2 : ℝ) / 4 = v_CS_9_3_3_M2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simpa using CS_9_3_3_f0_5
  · simpa using CS_9_3_3_L0_5
  · simpa using CS_9_3_3_M0_5
  · simpa using CS_9_3_3_f1
  · simpa using CS_9_3_3_L1
  · simpa using CS_9_3_3_M1
  · simpa using CS_9_3_3_f1_5
  · simpa using CS_9_3_3_L1_5
  · simpa using CS_9_3_3_M1_5
  · simpa using CS_9_3_3_f2
  · simpa using CS_9_3_3_L2
  · simpa using CS_9_3_3_M2

/-- CS-9.4-4 (CS L502–505), class A: G = c = 1, m₁ = 500, m₂ = 250, d = 10000, a = 1/10000:
B through first and second order and 2B, exact; the double-counting expression
m₁√(1 − 2am₂) + m₂√(1 − 2am₁) and the two sequential insertions, within the printed digits
(they agree only through first order). -/
theorem CS_9_4_4 :
    (500 : ℝ) + 250 - 1 / 10000 * 500 * 250 = v_CS_9_4_4_B1 ∧
    (500 : ℝ) + 250 - 1 / 10000 * 500 * 250 - (1 / 10000) ^ 2 * 500 * 250 * (500 + 250) / 2
      = v_CS_9_4_4_B2 ∧
    2 * ((500 : ℝ) + 250 - 1 / 10000 * 500 * 250 - (1 / 10000) ^ 2 * 500 * 250 * (500 + 250) / 2)
      = v_CS_9_4_4_2B ∧
    |500 * Real.sqrt (1 - 2 * (1 / 10000) * 250) + 250 * Real.sqrt (1 - 2 * (1 / 10000) * 500)
      - v_CS_9_4_4_dbl| < t_CS_9_4_4_dbl ∧
    |500 + 250 * Real.sqrt (1 - 2 * (1 / 10000) * 500) - v_CS_9_4_4_s1| < t_CS_9_4_4_s1 ∧
    |250 + 500 * Real.sqrt (1 - 2 * (1 / 10000) * 250) - v_CS_9_4_4_s2| < t_CS_9_4_4_s2 :=
  ⟨CS_9_4_4_B1, CS_9_4_4_B2, CS_9_4_4_2B, CS_9_4_4_dbl, CS_9_4_4_s1, CS_9_4_4_s2⟩

end GUT.WorkIntegral

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.WorkIntegral.CS_6_7
#print axioms GUT.WorkIntegral.CS_7_4
#print axioms GUT.WorkIntegral.xs_eq
#print axioms GUT.WorkIntegral.CS_8_4
#print axioms GUT.WorkIntegral.rpow_three_halves
#print axioms GUT.WorkIntegral.CS_9_1_4
#print axioms GUT.WorkIntegral.CS_9_3_3
#print axioms GUT.WorkIntegral.CS_9_4_4
-- end of axiom audit
