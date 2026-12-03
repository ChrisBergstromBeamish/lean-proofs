import Gemini.A.Numbers

/-!
# Gemini · A · Relay (contract D.3; update U.10): W6 §§6–10 and CS §§13.6–13.10

Certified module (no `sorry`, no `axiom`). The statements are about the functions f, |f|, H and
their ratios at the stated radii; none requires a body to be held at rest. A frame held at rest is
a way to calculate what a frame at that place would read (the author's words, HINT, 28 Nov 2026).

Premises (contract B.2, update U.5), each at its label: P-W6-ESC, P-W6-FIN, P-W6-PHOTON,
P-W6-HAND, P-W6-RELAYCLK, P-W6-HALFTURN, P-W6-TREV (UNTRACED, L2); their sources in the gravity
paper: P-RP-COUNT, P-RP-PHOTON, P-RP-READ, P-RP-INT (UNTRACED), P-RP-JOIN and P-RP-TIME2 (rules
adopted in the source, on the law list; rule 10: how the two sides of L join, and how a held
frame's clock inside L relates to the far time for a passage beyond its causal boundary, is not
yet understood from the premises). Rule 8: the step these claims touch is general relativity's
merging of the frames' values into one event horizon (P-L3-GRINT, the step under attack).

Printed numbers enter as the generated constants `Numbers.v_…`, `Numbers.t_…`.
-/

open Real Filter Topology MeasureTheory Set

set_option linter.unusedVariables false

namespace GUT.Relay
open Numbers

/-! ### W6 §6 -/

/-- W6-6-1 (W6 L225 → new L227; CS L974), class A, P-W6-ESC (UNTRACED): v_esc(r) = c√(L/r) (from
e = 1 = γf, CS-5-1) and f(r) = √(1 − L/r) (CS-6-3) give v_esc(L) = c and f(L) = 0; the held
frame at L is the one-sided limit r → L⁺ (CS-6-9). -/
theorem W6_6_1 (L c : ℝ) (hL : 0 < L) (hc : 0 < c) :
    c * Real.sqrt (L / L) = c ∧ Real.sqrt (1 - L / L) = 0 := by
  rw [div_self hL.ne']; simp

/-- W6-6-2 (W6 L225; CS L974), class B: the components of CS-7-2 and K = 12L²/r⁶ have finite
limits as r → L⁺ (K → 12/L⁴). -/
theorem W6_6_2 (L : ℝ) (hL : 0 < L) :
    Tendsto (fun r => 12 * L ^ 2 / r ^ 6) (𝓝[>] L) (𝓝 (12 / L ^ 4)) ∧
    Tendsto (fun r => -L / r ^ 3) (𝓝[>] L) (𝓝 (-1 / L ^ 2)) ∧
    Tendsto (fun r => L / (2 * r ^ 3)) (𝓝[>] L) (𝓝 (1 / (2 * L ^ 2))) := by
  have hL0 := hL.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h : ContinuousAt (fun r : ℝ => 12 * L ^ 2 / r ^ 6) L :=
      continuousAt_const.div (continuousAt_id.pow 6) (pow_ne_zero 6 hL0)
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi L))
    convert this using 2; field_simp
  · have h : ContinuousAt (fun r : ℝ => -L / r ^ 3) L :=
      continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hL0)
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi L))
    convert this using 2; field_simp
  · have h : ContinuousAt (fun r : ℝ => L / (2 * r ^ 3)) L :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
        (mul_pos two_pos (pow_pos hL 3)).ne'
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi L))
    convert this using 2; field_simp

/-- The algebra of W6-6-3: with a² = 1 − F, b² = 1 − F/e², (a − b)/(1 − ab) equals
(1 − e²)(1 + ab)/((a + b)(e² + 1 − F)). -/
theorem W6_6_3_identity (F e a b : ℝ) (he : 0 < e) (ha2 : a ^ 2 = 1 - F) (hb2 : e ^ 2 * b ^ 2 = e ^ 2 - F)
    (hD : 1 - a * b ≠ 0) (hQ : (a + b) * (e ^ 2 + 1 - F) ≠ 0) :
    (a - b) / (1 - a * b) = (1 - e ^ 2) * (1 + a * b) / ((a + b) * (e ^ 2 + 1 - F)) := by
  rw [div_eq_div_iff hD hQ]
  apply mul_left_cancel₀ (pow_ne_zero 2 he.ne')
  linear_combination (e ^ 2 * (e ^ 2 + 1 - F) + (1 - e ^ 2) * (e ^ 2 - F)) * ha2 +
    (-(e ^ 2 + 1 - F) + (1 - e ^ 2) * a ^ 2) * hb2

/-- W6-6-3 (W6 L225; CS L974), class B after update 1 (U.3.2, U.10): the extra outward speed at
r → L⁺ that takes a free frame of count e to marginal escape (count 1) is local special
relativity's (P-CS-A1, IMPORT) composition of β₁ = √(1 − F) and β_e = √(1 − F/e²) (CS-9.1-1),
F = 1 − L/r; its limit is (1 − e²)/(1 + e²). Source: the gravity paper's audit appendix A, item
5 (RP L12840). For e ≥ 1 the limit is ≤ 0: no extra speed is needed. Exterior laws only; no
law at r = L is used (the limit is one-sided). -/
theorem W6_6_3 (L e : ℝ) (hL : 0 < L) (he : 0 < e) :
    Tendsto (fun r : ℝ => (Real.sqrt (1 - (1 - L / r)) - Real.sqrt (1 - (1 - L / r) / e ^ 2)) /
        (1 - Real.sqrt (1 - (1 - L / r)) * Real.sqrt (1 - (1 - L / r) / e ^ 2)))
      (𝓝[>] L) (𝓝 ((1 - e ^ 2) / (1 + e ^ 2))) ∧
    (1 ≤ e → (1 - e ^ 2) / (1 + e ^ 2) ≤ 0) := by
  refine ⟨?_, fun h1 => div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)⟩
  set g : ℝ → ℝ := fun r => (1 - e ^ 2) * (1 + Real.sqrt (1 - (1 - L / r)) *
      Real.sqrt (1 - (1 - L / r) / e ^ 2)) / ((Real.sqrt (1 - (1 - L / r)) +
      Real.sqrt (1 - (1 - L / r) / e ^ 2)) * (e ^ 2 + 1 - (1 - L / r))) with hg
  have he2 : 0 < e ^ 2 := by positivity
  have hgL : g L = (1 - e ^ 2) / (1 + e ^ 2) := by
    simp only [hg, div_self hL.ne', sub_self, zero_div, sub_zero, Real.sqrt_one]
    field_simp; ring
  have hgc : ContinuousAt g L := by
    have hF : ContinuousAt (fun r : ℝ => 1 - L / r) L :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hL.ne')
    have ha : ContinuousAt (fun r : ℝ => Real.sqrt (1 - (1 - L / r))) L :=
      (continuousAt_const.sub hF).sqrt
    have hb : ContinuousAt (fun r : ℝ => Real.sqrt (1 - (1 - L / r) / e ^ 2)) L :=
      (continuousAt_const.sub (hF.div_const _)).sqrt
    refine ContinuousAt.div (continuousAt_const.mul (continuousAt_const.add (ha.mul hb)))
      ((ha.add hb).mul (continuousAt_const.sub hF)) ?_
    have : (0 : ℝ) < (Real.sqrt (1 - (1 - L / L)) + Real.sqrt (1 - (1 - L / L) / e ^ 2)) *
        (e ^ 2 + 1 - (1 - L / L)) := by
      rw [div_self hL.ne']; norm_num; positivity
    exact this.ne'
  have hlim : Tendsto g (𝓝[>] L) (𝓝 ((1 - e ^ 2) / (1 + e ^ 2))) := by
    rw [← hgL]; exact hgc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  -- on L < r with F(r) < e², the expression equals g
  have hFt : Tendsto (fun r : ℝ => 1 - L / r) (𝓝[>] L) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ => 1 - L / r) L :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hL.ne')
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi L))
    simpa [div_self hL.ne'] using this
  filter_upwards [self_mem_nhdsWithin, hFt.eventually (gt_mem_nhds he2)] with r hr hFe
  have hr' : L < r := hr
  set F := 1 - L / r with hFdef
  have hF0 : 0 < F := Lemmas.one_sub_div_pos hL hr'
  have hF1 : F < 1 := Lemmas.one_sub_div_lt_one hL hr'
  set a := Real.sqrt (1 - F)
  set b := Real.sqrt (1 - F / e ^ 2)
  have ha2 : a ^ 2 = 1 - F := Real.sq_sqrt (by linarith)
  have hb0 : 0 < 1 - F / e ^ 2 := by rw [sub_pos, div_lt_one he2]; exact hFe
  have hb2 : b ^ 2 = 1 - F / e ^ 2 := Real.sq_sqrt hb0.le
  have hb2' : e ^ 2 * b ^ 2 = e ^ 2 - F := by rw [hb2]; field_simp
  have hapos : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hbpos : 0 < b := Real.sqrt_pos.2 hb0
  have ha1 : a < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hb1 : b < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have : 0 < F / e ^ 2 := div_pos hF0 he2
    linarith
  have hD : 1 - a * b ≠ 0 := by nlinarith
  have hQ : (a + b) * (e ^ 2 + 1 - F) ≠ 0 := by
    apply mul_ne_zero <;> nlinarith
  exact (W6_6_3_identity F e a b he ha2 hb2' hD hQ).symm

/-- W6-6-5 (W6 L229 → new L233, L319 → L323; CS L976, L1040), class A, P-W6-FIN (UNTRACED;
source P-RP-COUNT): for 0 < r < L with f_in(r) := √(L/r − 1), e = γ f_in with γ = 1 holds iff
r = L/(1 + e²); L = 1000, e = 1/2 gives the printed r = 800. -/
theorem W6_6_5 (L e r : ℝ) (hL : 0 < L) (he : 0 < e) (hr : 0 < r) (hrL : r < L) :
    (e = 1 * Real.sqrt (L / r - 1) ↔ r = L / (1 + e ^ 2)) ∧
      (1000 : ℝ) / (1 + (1 / 2) ^ 2) = v_W6_6_5_n := by
  refine ⟨?_, W6_6_5_n⟩
  have hpos : 0 < L / r - 1 := by rw [sub_pos, one_lt_div hr]; exact hrL
  rw [one_mul]
  constructor
  · intro h
    have h2 : e ^ 2 = L / r - 1 := by rw [h, Real.sq_sqrt hpos.le]
    field_simp at h2 ⊢; linarith
  · intro h
    have h2 : L / r - 1 = e ^ 2 := by rw [h]; field_simp; ring
    rw [h2, Real.sqrt_sq he.le]

/-- W6-6-6 (W6 L233 → new L237, L319; CS L978, L1040), class B: from CS-9.1-1 on r > L,
(dr/dτ)² = c²(e² − F) → c²e² as r → L⁺; the value at r = L is the one-sided limit from the
exterior, where CS-9.1-1 is stated (contract B.6 item 4; no continuation across L assumed). -/
theorem W6_6_6 (L c e : ℝ) (hL : 0 < L) (hc : 0 < c) (he : 0 < e) :
    Tendsto (fun r => c * Real.sqrt (e ^ 2 - (1 - L / r))) (𝓝[>] L) (𝓝 (c * e)) := by
  have h : ContinuousAt (fun r : ℝ => c * Real.sqrt (e ^ 2 - (1 - L / r))) L :=
    continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.sub
      (continuousAt_const.div continuousAt_id hL.ne'))).sqrt
  have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi L))
  simpa [div_self hL.ne', Real.sqrt_sq he.le] using this

/-- W6-6-8 (W6 L233 → new L237; CS L978), class A: W6-6-3's formula at e = 1/2 gives the printed
0.6 (c(1 − e²)/(1 + e²) = 3c/5). No longer conditional on a blocked claim: W6-6-3 is certified
above (`W6_6_3`), update U.3.2. -/
theorem W6_6_8 : (1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2) ^ 2) = v_W6_6_8_n := W6_6_8_n

/-- W6-6-10 (W6 L237 → new L241; CS L980), class A, with the stated counts P-W6-PHOTON
(UNTRACED; source P-RP-PHOTON: fE for a source at rest, (e − √(e² − F))E falling in,
(e + √(e² − F))E on its way out): at F = 0 and e ≥ 0, (e + √e²)E = 2eE, which is E at e = 1/2;
(e − √e²)E = 0; f(L)E = 0. -/
theorem W6_6_10 (e E L : ℝ) (he : 0 ≤ e) (hL : 0 < L) :
    (e + Real.sqrt (e ^ 2 - 0)) * E = 2 * e * E ∧ (e - Real.sqrt (e ^ 2 - 0)) * E = 0 ∧
      2 * (1 / 2 : ℝ) * E = E ∧ Real.sqrt (1 - L / L) * E = 0 := by
  rw [sub_zero, Real.sqrt_sq he, div_self hL.ne']
  refine ⟨by ring, by ring, by ring, by simp⟩

/-- W6-6-12 (W6 L241 → new L245; CS L982), class A: for 0 < r < L, z² = 1 − L/r in ℂ iff
z = ±i√|1 − L/r| (the cross-horizon clock-rate ratios). Part (i), the divergence of A's time,
is W6-7-6. -/
theorem W6_6_12 (L r : ℝ) (hr : 0 < r) (hrL : r < L) (z : ℂ) :
    z ^ 2 = ((1 - L / r : ℝ) : ℂ) ↔
      z = Complex.I * (Real.sqrt |1 - L / r| : ℂ) ∨ z = -Complex.I * (Real.sqrt |1 - L / r| : ℂ) := by
  have hneg : 1 - L / r < 0 := by rw [sub_neg, one_lt_div hr]; exact hrL
  have hs : (Real.sqrt |1 - L / r|) ^ 2 = -(1 - L / r) := by
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg hneg]
  have hw : ((1 - L / r : ℝ) : ℂ) = (Complex.I * (Real.sqrt |1 - L / r| : ℂ)) ^ 2 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs]; push_cast; ring
  rw [hw, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> rw [h] <;> ring

/-! ### W6 §7 -/

/-- The interior factor on one root branch (P-W6-FIN; E-39 closed by P-RP-READ, update U.11:
the same root on one side). -/
noncomputable def fin (L r : ℝ) : ℂ := Complex.I * (Real.sqrt (L / r - 1) : ℂ)

/-- W6-7-1 (W6 L249 → new L253; CS L995), class A, P-W6-HAND (UNTRACED; source P-RP-READ: "a
frame P reads what a frame Q read times f_Q/f_P"): for r_Q, r_P both in (0, L), with f on one root
branch on that side, f_Q/f_P is real and positive. -/
theorem W6_7_1 (L rQ rP : ℝ) (hQ : 0 < rQ ∧ rQ < L) (hP : 0 < rP ∧ rP < L) :
    fin L rQ / fin L rP = (Real.sqrt ((L / rQ - 1) / (L / rP - 1)) : ℂ) ∧
      0 < Real.sqrt ((L / rQ - 1) / (L / rP - 1)) := by
  have hq : 0 < L / rQ - 1 := by rw [sub_pos, one_lt_div hQ.1]; exact hQ.2
  have hp : 0 < L / rP - 1 := by rw [sub_pos, one_lt_div hP.1]; exact hP.2
  have hsp : (Real.sqrt (L / rP - 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  refine ⟨?_, Real.sqrt_pos.2 (div_pos hq hp)⟩
  unfold fin
  rw [Real.sqrt_div' _ hp.le]
  push_cast
  field_simp

/-- W6-7-2 (W6 L251 → new L255; CS L998), class A, P-W6-HAND: with L = 1000,
|f(200)|/|f(r)| = 2/√(L/r − 1) equals 6, 2√99, 2√999, 2√9999, 2√99999 exactly, and the printed
19.900, 63.214, 199.990, 632.452 within half a unit of their last digit. -/
theorem W6_7_2 :
    Real.sqrt (1000 / 200 - 1) / Real.sqrt (1000 / 900 - 1) = 6 ∧
    Real.sqrt (1000 / 200 - 1) / Real.sqrt (1000 / 990 - 1) = 2 * Real.sqrt 99 ∧
    Real.sqrt (1000 / 200 - 1) / Real.sqrt (1000 / 999 - 1) = 2 * Real.sqrt 999 ∧
    Real.sqrt (1000 / 200 - 1) / Real.sqrt (1000 / (9999 / 10) - 1) = 2 * Real.sqrt 9999 ∧
    Real.sqrt (1000 / 200 - 1) / Real.sqrt (1000 / (99999 / 100) - 1) = 2 * Real.sqrt 99999 ∧
    |2 * Real.sqrt 99 - v_W6_7_2_99| < t_W6_7_2_99 ∧ |2 * Real.sqrt 999 - v_W6_7_2_999| < t_W6_7_2_999 ∧
    |2 * Real.sqrt 9999 - v_W6_7_2_9999| < t_W6_7_2_9999 ∧
    |2 * Real.sqrt 99999 - v_W6_7_2_99999| < t_W6_7_2_99999 := by
  have key : ∀ q n : ℝ, 0 < q → 4 / q = 4 * n → 0 ≤ n →
      Real.sqrt 4 / Real.sqrt q = 2 * Real.sqrt n := by
    intro q n hq h hn
    rw [← Real.sqrt_div' _ hq.le, h, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : (1000 : ℝ) / 200 - 1 = 4 := by norm_num
  rw [h4]
  refine ⟨?_, ?_, ?_, ?_, ?_, W6_7_2_99, W6_7_2_999, W6_7_2_9999, W6_7_2_99999⟩
  · have := key (1000 / 900 - 1) 9 (by norm_num) (by norm_num) (by norm_num)
    rw [this, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · exact key _ 99 (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 999 (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 9999 (by norm_num) (by norm_num) (by norm_num)
  · exact key _ 99999 (by norm_num) (by norm_num) (by norm_num)

/-- W6-7-3 (W6 L251; CS L992, L998), class A, P-W6-HAND: for nonzero f₀, …, f_n,
∏_{k<n} f_k/f_{k+1} = f₀/f_n. The chain is a chain of frames with f ≠ 0, as the source steps
through intermediate frames and holds no frame at C (E-20 closed, update U.11; V6's "f_C" in
the chain is wording the source does not use). -/
theorem W6_7_3 (f : ℕ → ℂ) (n : ℕ) (hf : ∀ k ≤ n, f k ≠ 0) :
    ∏ k ∈ Finset.range n, f k / f (k + 1) = f 0 / f n := by
  induction n with
  | zero => simp [div_self (hf 0 le_rfl)]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun k hk => hf k (Nat.le_succ_of_le hk))]
    have h1 := hf n (Nat.le_succ n)
    field_simp

/-- H(r) = r + L ln|r/L − 1| (W6 L255). -/
noncomputable def H (L r : ℝ) : ℝ := r + L * Real.log |r / L - 1|

theorem H_hasDerivAt (L s : ℝ) (hL : 0 < L) (hs : s ≠ L) :
    HasDerivAt (H L) (1 + 1 / (s - L) * L) s := by
  have hne : s / L - 1 ≠ 0 := by
    intro h; apply hs; field_simp at h; linarith
  have hlog : HasDerivAt (fun x => Real.log (x / L - 1)) ((1 / L) / (s / L - 1)) s :=
    (((hasDerivAt_id' s).div_const L).sub_const 1).log hne
  have hH : H L = fun x => x + L * Real.log (x / L - 1) := by
    funext x; simp [H, Real.log_abs]
  rw [hH]
  have h2 := (hasDerivAt_id' s).add (hlog.const_mul L)
  convert h2 using 1
  have : s - L ≠ 0 := sub_ne_zero.2 hs
  have key : (1 / L) / (s / L - 1) = 1 / (s - L) := by field_simp
  rw [key]; ring

/-- W6-7-4 (W6 L255 → new L259; CS L1000), class B, P-W6-RELAYCLK (UNTRACED: dℓ = dr/|f|,
h = |f|/|f_A|; source RP L813): c T_A from c dT_A/dr = |f_A|/|1 − L/r| on R_A ≤ r < L with
T_A(R_A) = 0 is |f_A|(H(R_A) − H(r)). -/
theorem W6_7_4 (L RA fA r : ℝ) (hL : 0 < L) (hRA : 0 < RA) (hRAr : RA ≤ r) (hrL : r < L) :
    ∫ s in RA..r, fA / |1 - L / s| = fA * (H L RA - H L r) := by
  have hmem : ∀ x ∈ uIcc RA r, 0 < x ∧ x < L := fun x hx => by
    rw [uIcc_of_le hRAr] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd : ∀ x ∈ uIcc RA r, HasDerivAt (fun s => -(fA * H L s)) (fA / |1 - L / x|) x := by
    intro x hx
    obtain ⟨hx0, hxL⟩ := hmem x hx
    have h := ((H_hasDerivAt L x hL hxL.ne).const_mul fA).neg
    convert h using 1
    have hneg : 1 - L / x < 0 := by rw [sub_neg, one_lt_div hx0]; exact hxL
    rw [abs_of_neg hneg]
    have : x - L ≠ 0 := sub_ne_zero.2 hxL.ne
    field_simp
    ring
  have hc : ContinuousOn (fun s => fA / |1 - L / s|) (uIcc RA r) := by
    intro x hx
    obtain ⟨hx0, hxL⟩ := hmem x hx
    have hneg : 1 - L / x < 0 := by rw [sub_neg, one_lt_div hx0]; exact hxL
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.div continuousAt_id
      hx0.ne')).abs (abs_pos.2 hneg.ne).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

/-- |r/1000 − 1| at the stated radii, and H at 200. -/
theorem H_eval (r q : ℝ) (hq : |r / 1000 - 1| = q) : H 1000 r = r + 1000 * Real.log q := by
  simp [H, hq]

/-- W6-7-5 (W6 L257 → new L261; CS L1003), class B: T_A at r = 900, 990, 999, 999.9, 999.99 and
the round trip 4(H(200) − H(900)), within half a unit of the printed digits (generated checks). -/
theorem W6_7_5 :
    |2 * (H 1000 200 - H 1000 900) - v_W6_7_5_900| < t_W6_7_5_900 ∧
    |2 * (H 1000 200 - H 1000 990) - v_W6_7_5_990| < t_W6_7_5_990 ∧
    |2 * (H 1000 200 - H 1000 999) - v_W6_7_5_999| < t_W6_7_5_999 ∧
    |2 * (H 1000 200 - H 1000 (9999 / 10)) - v_W6_7_5_9999_10| < t_W6_7_5_9999_10 ∧
    |2 * (H 1000 200 - H 1000 (99999 / 100)) - v_W6_7_5_99999_100| < t_W6_7_5_99999_100 ∧
    |4 * (H 1000 200 - H 1000 900) - v_W6_7_5_mirror| < t_W6_7_5_mirror := by
  rw [H_eval 200 (4 / 5) (by norm_num), H_eval 900 (1 / 10) (by norm_num),
    H_eval 990 (1 / 100) (by norm_num), H_eval 999 (1 / 1000) (by norm_num),
    H_eval (9999 / 10) (1 / 10000) (by norm_num), H_eval (99999 / 100) (1 / 100000) (by norm_num)]
  exact ⟨W6_7_5_900, W6_7_5_990, W6_7_5_999, W6_7_5_9999_10, W6_7_5_99999_100, W6_7_5_mirror⟩

/-- W6-7-6 (W6 L257 → new L261; CS L1003), class B: T_A(r) → +∞ as r → L⁻. E-34 closed (update
U.11): both readings of "A's causal horizon" give r = L for A. -/
theorem W6_7_6 (L RA fA : ℝ) (hL : 0 < L) (hRA : 0 < RA) (hRAL : RA < L) (hfA : 0 < fA) :
    Tendsto (fun r => fA * (H L RA - H L r)) (𝓝[<] L) atTop := by
  have habs : Tendsto (fun r : ℝ => |r / L - 1|) (𝓝[<] L) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt (fun r : ℝ => |r / L - 1|) L := by fun_prop
      have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio L))
      simpa [div_self hL.ne'] using this
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : r < L := hr
      have hne : r / L - 1 ≠ 0 := by
        intro h; field_simp at h; linarith
      exact abs_pos.2 hne
  have hlog := Real.tendsto_log_nhdsGT_zero.comp habs
  have h1 : Tendsto (fun r => L * Real.log |r / L - 1|) (𝓝[<] L) atBot :=
    hlog.const_mul_atBot hL
  have h2 : Tendsto (fun r => H L r) (𝓝[<] L) atBot := by
    have hr : Tendsto (fun r : ℝ => r) (𝓝[<] L) (𝓝 L) := nhdsWithin_le_nhds
    exact hr.add_atBot h1
  have h3 : Tendsto (fun r => H L RA - H L r) (𝓝[<] L) atTop := by
    refine (tendsto_atTop_add_const_left _ (H L RA) (tendsto_neg_atBot_atTop.comp h2)).congr ?_
    intro r; simp [sub_eq_add_neg]
  exact h3.const_mul_atTop hfA

/-- W6-7-7 (W6 L259–261 → new L263–265; CS L1004–1005), class A: f(L) = 0; f_Q/f(r_P) → ∞ as
r_P → L⁺; f(L)/f_P = 0. The result that no frame can be held at rest at L is computed here, not
demanded (contract B.5 item 5). -/
theorem W6_7_7 (L fQ fP : ℝ) (hL : 0 < L) (hQ : 0 < fQ) :
    Real.sqrt (1 - L / L) = 0 ∧ Real.sqrt (1 - L / L) / fP = 0 ∧
      ∀ K > 0, ∃ δ > 0, ∀ r, L < r → r < L + δ → K < fQ / Real.sqrt (1 - L / r) := by
  have h0 : Real.sqrt (1 - L / L) = 0 := by rw [div_self hL.ne']; simp
  refine ⟨h0, by rw [h0, zero_div], ?_⟩
  intro K hK
  refine ⟨L * (fQ / K) ^ 2, by positivity, ?_⟩
  intro r hr1 hr2
  have hr0 : 0 < r := lt_trans hL hr1
  have hpos : 0 < 1 - L / r := Lemmas.one_sub_div_pos hL hr1
  have hs : 0 < Real.sqrt (1 - L / r) := Real.sqrt_pos.2 hpos
  have hlt : 1 - L / r < (fQ / K) ^ 2 := by
    have : 1 - L / r = (r - L) / r := by field_simp
    rw [this, div_lt_iff₀ hr0]
    have : r - L < L * (fQ / K) ^ 2 := by linarith
    have hfk : 0 ≤ (fQ / K) ^ 2 := by positivity
    nlinarith
  have hsq : Real.sqrt (1 - L / r) < fQ / K := by
    rw [Real.sqrt_lt' (by positivity)]; exact hlt
  rw [lt_div_iff₀ hs]
  calc K * Real.sqrt (1 - L / r) < K * (fQ / K) := by gcongr
    _ = fQ := by field_simp

/-! ### W6 §8 -/

/-- W6-8-1 (W6 L273 → new L277; CS L1013), class A, P-W6-HAND (source P-RP-READ): f(200)² = −4,
f(1100)² = 1/11, ratio −44 (printed); z² = −44 iff z = ±√44 i; √44 within half a unit of the
printed 6.633; independence of the straddling frames by W6-7-3. The ± comes from the root
branch inside L (E-39 closed by P-RP-READ: the same root on one side). -/
theorem W6_8_1 :
    ((1 : ℝ) - 1000 / 200) / (1 - 1000 / 1100) = v_W6_8_1_ratio ∧
    (∀ z : ℂ, z ^ 2 = ((((1 : ℝ) - 1000 / 200) / (1 - 1000 / 1100) : ℝ) : ℂ) ↔
      z = Complex.I * Real.sqrt 44 ∨ z = -Complex.I * Real.sqrt 44) ∧
    |Real.sqrt 44 - v_W6_8_1_n| < t_W6_8_1_n := by
  refine ⟨W6_8_1_ratio, ?_, W6_8_1_n⟩
  intro z
  have h44 : (((1 : ℝ) - 1000 / 200) / (1 - 1000 / 1100) : ℝ) = -(Real.sqrt 44) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hw : ((((1 : ℝ) - 1000 / 200) / (1 - 1000 / 1100) : ℝ) : ℂ) =
      (Complex.I * (Real.sqrt 44 : ℂ)) ^ 2 := by
    rw [h44, mul_pow, Complex.I_sq]; push_cast; ring
  rw [hw, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> rw [h] <;> ring

/-- W6-8-2 (W6 L277 → new L281; CS L1015), class A after update 1 (U.3.2, U.10), conditional on
the gravity paper's second adopted rule P-RP-TIME2 (`hrule`; UNTRACED, on the law list; rule 10:
how a held frame's clock inside L relates to the far time for a passage beyond its causal
boundary is not yet understood from the premises): dT_A = −|f_A| dt, with
|f_A| = √|1 − L/r_A| = 2 at r_A = 200, L = 1000. -/
theorem W6_8_2 (dT dt : ℝ) (hrule : dT = -Real.sqrt |1 - (1000 : ℝ) / 200| * dt) :
    dT = -2 * dt := by
  rw [hrule, show |1 - (1000 : ℝ) / 200| = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- W6-8-3 (W6 L277 → new L281; CS L1015), class A: on the far observer's ruler and clock the
outward radial light speed c(1 − L/r) is c/11 at r = 1100 and −c/9 at r = 900 (the exterior
expression evaluated at r = 900 as written); the printed +0.0909 and −0.111 (in magnitude). -/
theorem W6_8_3 (c : ℝ) :
    c * (1 - 1000 / 1100) = c / 11 ∧ c * (1 - 1000 / 900) = -c / 9 ∧
      |(1 : ℝ) / 11 - v_W6_8_3_out| < t_W6_8_3_out ∧ |(1 : ℝ) / 9 - v_W6_8_3_in| < t_W6_8_3_in := by
  refine ⟨by ring, by ring, W6_8_3_out, W6_8_3_in⟩

/-- The integrand of the far observer's coordinate time: c dt = dr/(1 − L/r) = r dr/(r − L). -/
noncomputable def ker (L : ℝ) (z : ℂ) : ℂ := z / (z - L)

/-- The real pieces of W6-8-4: ∫ r/(r − L) dr = (b − a) + L(log|b − L| − log|a − L|) on an
interval that does not contain L. -/
theorem ker_real_integral (L a b : ℝ) (hab : a ≤ b) (hL : ∀ x ∈ Icc a b, x ≠ L) :
    ∫ r in a..b, ker L (r : ℂ) = (((b - a) + L * (Real.log |b - L| - Real.log |a - L|) : ℝ) : ℂ) := by
  have hpt : ∀ r : ℝ, ker L (r : ℂ) = ((r / (r - L) : ℝ) : ℂ) := by
    intro r; unfold ker; push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun r => r + L * Real.log (r - L)) (x / (x - L)) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hne : x - L ≠ 0 := sub_ne_zero.2 (hL x hx)
    have h1 : HasDerivAt (fun r : ℝ => r - L) 1 x := (hasDerivAt_id' x).sub_const L
    have h := (hasDerivAt_id' x).add ((h1.log hne).const_mul L)
    convert h using 1
    field_simp
    ring
  have hc : ContinuousOn (fun r => r / (r - L)) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (continuousAt_id.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.2 (hL x hx))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, Real.log_abs,
    Real.log_abs]
  ring

/-- The half-turn piece of W6-8-4: on z = L + ρe^{iθ}, θ from π to 0, ∫ ker · dz = 2ρ − iπL. -/
theorem ker_halfturn (L ρ : ℝ) (hρ : 0 < ρ) :
    ∫ θ in π..0, ker L (L + ρ * Complex.exp (θ * Complex.I)) * (ρ * Complex.I * Complex.exp (θ * Complex.I))
      = 2 * ρ - L * π * Complex.I := by
  have hpt : ∀ θ : ℝ, ker L (L + ρ * Complex.exp (θ * Complex.I)) *
      (ρ * Complex.I * Complex.exp (θ * Complex.I)) =
      L * Complex.I + ρ * Complex.I * Complex.exp (θ * Complex.I) := by
    intro θ
    unfold ker
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have he := Complex.exp_ne_zero (θ * Complex.I)
    rw [show (L : ℂ) + ρ * Complex.exp (θ * Complex.I) - L = ρ * Complex.exp (θ * Complex.I) by ring]
    field_simp
  simp_rw [hpt]
  have hd : ∀ x ∈ uIcc π 0, HasDerivAt (fun θ : ℝ => L * Complex.I * θ + ρ * Complex.exp (θ * Complex.I))
      (L * Complex.I + ρ * Complex.I * Complex.exp (x * Complex.I)) x := by
    intro x _
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have h2 := ((h1.mul_const Complex.I).cexp).const_mul (ρ : ℂ)
    have h3 := (h1.const_mul (L * Complex.I)).add h2
    convert h3 using 1
    ring
  have hc : ContinuousOn (fun θ : ℝ => (L : ℂ) * Complex.I + ρ * Complex.I * Complex.exp (θ * Complex.I))
      (uIcc π 0) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have e0 : Complex.exp ((0 : ℝ) * Complex.I) = 1 := by simp
  have epi : Complex.exp ((π : ℝ) * Complex.I) = -1 := by
    rw [Complex.exp_mul_I]; simp
  rw [e0, epi]
  push_cast
  ring

/-- W6-8-4 (W6 L281 → new L285; CS L1017), class B, along a path that passes r = L on a
half-circle of radius ρ in the upper half plane (the stated choice P-W6-HALFTURN; source
P-RP-JOIN, a rule adopted in the source, on the law list; rule 10: how the two sides of L join
is not yet understood from the premises); the lower half plane gives the conjugate. The far
travel time from A (200) to D (1100) is 900 − 1000 ln 8 − 1000πi, independent of ρ; the printed
−1,179.4 and 3,141.6, and the scaled values 6,283.2 and 2,358.9 (added); (2i)·(value);
1/(i s) = −i/s. Conditional, for step (2), on W6-8-2's relation, which is the named premise
P-RP-TIME2 (no blocked claim, update U.11.4). -/
theorem W6_8_4 (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 100) :
    ((∫ r in (200 : ℝ)..(1000 - ρ), ker 1000 r) +
      (∫ θ in π..0, ker 1000 (1000 + ρ * Complex.exp (θ * Complex.I)) *
        (ρ * Complex.I * Complex.exp (θ * Complex.I))) +
      (∫ r in (1000 + ρ : ℝ)..1100, ker 1000 r))
        = (900 : ℂ) - 1000 * Real.log 8 - 1000 * π * Complex.I ∧
    |(900 : ℝ) - 1000 * Real.log 8 - v_W6_8_4_re| < t_W6_8_4_re ∧
    |1000 * π - v_W6_8_4_im| < t_W6_8_4_im ∧
    |2000 * π - v_W6_8_4_sre| < t_W6_8_4_sre ∧
    |-(2 * ((900 : ℝ) - 1000 * Real.log 8)) - v_W6_8_4_sim| < t_W6_8_4_sim ∧
    (2 * Complex.I) * ((900 : ℂ) - 1000 * Real.log 8 - 1000 * π * Complex.I)
      = (2000 * π : ℂ) + 2 * (900 - 1000 * Real.log 8) * Complex.I ∧
    ∀ s : ℝ, 0 < s → 1 / (Complex.I * s) = -Complex.I / s := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  refine ⟨?_, W6_8_4_re, W6_8_4_im, W6_8_4_sre, W6_8_4_sim, ?_, ?_⟩
  · have h1 := ker_real_integral 1000 200 (1000 - ρ) (by linarith)
      (fun x hx => by intro h; rw [h] at hx; linarith [hx.2])
    have h3 := ker_real_integral 1000 (1000 + ρ) 1100 (by linarith)
      (fun x hx => by intro h; rw [h] at hx; linarith [hx.1])
    have h2 := ker_halfturn 1000 ρ hρ0
    push_cast at h2
    rw [h1, h3, h2]
    have hl1 : Real.log |1000 - ρ - 1000| = Real.log ρ := by
      rw [show (1000 : ℝ) - ρ - 1000 = -ρ by ring, abs_neg, abs_of_pos hρ0]
    have hl2 : Real.log |(200 : ℝ) - 1000| = Real.log 800 := by norm_num
    have hl3 : Real.log |(1100 : ℝ) - 1000| = Real.log 100 := by norm_num
    have hl4 : Real.log |1000 + ρ - 1000| = Real.log ρ := by
      rw [show (1000 : ℝ) + ρ - 1000 = ρ by ring, abs_of_pos hρ0]
    have hl8 : Real.log 800 - Real.log 100 = Real.log 8 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [hl1, hl2, hl3, hl4]
    have : (((1000 - ρ - 200) + 1000 * (Real.log ρ - Real.log 800) : ℝ) : ℂ) +
        (2 * ρ - 1000 * π * Complex.I) +
        (((1100 - (1000 + ρ)) + 1000 * (Real.log 100 - Real.log ρ) : ℝ) : ℂ) =
        ((900 - 1000 * (Real.log 800 - Real.log 100) : ℝ) : ℂ) - 1000 * π * Complex.I := by
      push_cast; ring
    rw [this, hl8]; push_cast; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · intro s hs
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
    rw [Complex.I_sq]; ring

/-- W6-8-5 (W6 L285 → new L289; CS L1019), class B, P-W6-HALFTURN (source P-RP-JOIN, on the law
list): for r > L, (2i)·(the contour value from 200 to r) = 2000π − i·cT(r) with
cT(r) = 2(H(200) − H(r)); cT(1100) within half a unit of the printed 2,358.9; cT has one zero r₀
in (1000, ∞), within half a unit of the printed 1,273.46 (the contract's signature asks 1/100; the
statement here is the stronger half-unit tolerance), positive before it and negative beyond. -/
theorem W6_8_5 :
    (∀ r, 1000 < r →
      (2 * Complex.I) * (((r - 200 : ℝ) : ℂ) + 1000 * Real.log ((r - 1000) / 800) - 1000 * π * Complex.I)
        = (2000 * π : ℂ) - Complex.I * ((2 * (H 1000 200 - H 1000 r) : ℝ) : ℂ)) ∧
    |2 * (H 1000 200 - H 1000 1100) - v_W6_8_5_D| < t_W6_8_5_D ∧
    ∃ r₀, 1000 < r₀ ∧ H 1000 200 = H 1000 r₀ ∧ |r₀ - v_W6_8_5_r0| < t_W6_8_5_r0 ∧
      (∀ r, 1000 < r → r < r₀ → 0 < H 1000 200 - H 1000 r) ∧
      (∀ r, r₀ < r → H 1000 200 - H 1000 r < 0) := by
  have H200 : H 1000 200 = 200 + 1000 * Real.log (4 / 5) := H_eval 200 (4 / 5) (by norm_num)
  have Hr : ∀ r, 1000 < r → H 1000 r = r + 1000 * Real.log (r / 1000 - 1) := by
    intro r hr
    exact H_eval r _ (abs_of_pos (by rw [sub_pos, one_lt_div (by norm_num)]; exact hr))
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hq : 0 < r / 1000 - 1 := by rw [sub_pos, one_lt_div (by norm_num)]; exact hr
    have hlog : Real.log ((r - 1000) / 800) = Real.log (r / 1000 - 1) - Real.log (4 / 5) := by
      rw [← Real.log_div hq.ne' (by norm_num)]; congr 1; field_simp; ring
    have hreal : 2 * (H 1000 200 - H 1000 r) =
        -(2 * ((r - 200) + 1000 * Real.log ((r - 1000) / 800))) := by
      rw [H200, Hr r hr, hlog]; ring
    rw [hreal]
    push_cast
    ring_nf; rw [Complex.I_sq]; ring
  · rw [H200, H_eval 1100 (1 / 10) (by norm_num)]; exact W6_8_5_D
  · -- H is strictly increasing on (1000, ∞)
    have hmono : StrictMonoOn (H 1000) (Ioi 1000) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi 1000)
      · intro x hx
        exact (H_hasDerivAt 1000 x (by norm_num) (ne_of_gt hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(H_hasDerivAt 1000 x (by norm_num) (ne_of_gt hx)).deriv]
        have : 0 < x - 1000 := by linarith [show (1000 : ℝ) < x from hx]
        positivity
    set lo := v_W6_8_5_r0 - t_W6_8_5_r0 with hlo
    set hi := v_W6_8_5_r0 + t_W6_8_5_r0 with hhi
    have hlo' : lo = 254691 / 200 := W6_8_5_r0_lo_eq
    have hhi' : hi = 254693 / 200 := W6_8_5_r0_hi_eq
    have hHlo : H 1000 lo < H 1000 200 := by
      rw [hlo', H200, H_eval _ (54691 / 200000) (by norm_num)]
      linarith [W6_8_5_r0_lo]
    have hHhi : H 1000 200 < H 1000 hi := by
      rw [hhi', H200, H_eval _ (54693 / 200000) (by norm_num)]
      linarith [W6_8_5_r0_hi]
    have hlohi : lo ≤ hi := by rw [hlo', hhi']; norm_num
    have hcont : ContinuousOn (H 1000) (Icc lo hi) := by
      intro x hx
      have hx' : 1000 < x := by rw [hlo'] at hx; linarith [hx.1]
      exact (H_hasDerivAt 1000 x (by norm_num) (ne_of_gt hx')).continuousAt.continuousWithinAt
    obtain ⟨r₀, hr₀, hHr₀⟩ := intermediate_value_Ioo hlohi hcont ⟨hHlo, hHhi⟩
    have hr₀1 : 1000 < r₀ := by rw [hlo'] at hr₀; linarith [hr₀.1]
    refine ⟨r₀, hr₀1, hHr₀.symm, ?_, ?_, ?_⟩
    · rw [abs_sub_lt_iff]; constructor <;> linarith [hr₀.1, hr₀.2]
    · intro r hr hrr
      have := hmono hr hr₀1 hrr
      linarith
    · intro r hrr
      have hr : (1000 : ℝ) < r := lt_trans hr₀1 hrr
      have := hmono hr₀1 hr hrr
      linarith

/-- g(x) = |x|eˣ and the right side of W6 L285 with x = (r − 1000)/1000. -/
noncomputable def gx (x : ℝ) : ℝ := |x| * Real.exp x
noncomputable def rhs (cT : ℝ) : ℝ := 4 / 5 * Real.exp (-(4 / 5) - cT / 2000)

theorem gx_strictAntiOn : StrictAntiOn gx (Icc (-(4 / 5)) 0) := by
  have heq : EqOn gx (fun x => -x * Real.exp x) (Icc (-(4 / 5)) 0) := by
    intro x hx; simp [gx, abs_of_nonpos hx.2]
  refine StrictAntiOn.congr ?_ heq.symm
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun x => -x * Real.exp x) (-Real.exp x + -x * Real.exp x) x := by
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' x).neg
    have := h1.mul (Real.hasDerivAt_exp x)
    convert this using 1; ring
  rw [hd.deriv]
  have : 0 < 1 + x := by linarith [hx.1]
  nlinarith [Real.exp_pos x]

theorem gx_strictMonoOn : StrictMonoOn gx (Ici 0) := by
  have heq : EqOn gx (fun x => x * Real.exp x) (Ici 0) := by
    intro x hx; simp [gx, abs_of_nonneg (show (0:ℝ) ≤ x from hx)]
  refine StrictMonoOn.congr ?_ heq.symm
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
  intro x hx
  rw [interior_Ici] at hx
  have hd : HasDerivAt (fun x => x * Real.exp x) (Real.exp x + x * Real.exp x) x := by
    have := (hasDerivAt_id' x).mul (Real.hasDerivAt_exp x)
    convert this using 1; ring
  rw [hd.deriv]
  have : (0 : ℝ) < x := hx
  nlinarith [Real.exp_pos x]

theorem rhs_pos (cT : ℝ) : 0 < rhs cT := by unfold rhs; positivity

theorem rhs_le (cT : ℝ) (h : 0 ≤ cT) : rhs cT ≤ gx (-(4 / 5)) := by
  unfold rhs gx
  rw [abs_of_neg (by norm_num)]
  have : Real.exp (-(4 / 5) - cT / 2000) ≤ Real.exp (-(4 / 5)) := Real.exp_le_exp.2 (by linarith)
  linarith

theorem rhs_strictAnti : StrictAnti rhs := by
  intro a b hab
  unfold rhs
  have : Real.exp (-(4 / 5) - b / 2000) < Real.exp (-(4 / 5) - a / 2000) :=
    Real.exp_lt_exp.2 (by linarith)
  linarith

/-- W6-8-6 (W6 L285 → new L289; CS L1019), class B, with the inner domain r ≥ 200 (E-24, a
hypothesis of the setup: the emission radius): for every cT ≥ 0 exactly one solution in
[200, 1000) and exactly one in (1000, ∞); every solution in the stated domain is within ε of
1000 for cT large. ("linked by the two half-turn paths" is interpretive.) -/
theorem W6_8_6 :
    (∀ cT, 0 ≤ cT → (∃! r, 200 ≤ r ∧ r < 1000 ∧ gx ((r - 1000) / 1000) = rhs cT) ∧
      (∃! r, 1000 < r ∧ gx ((r - 1000) / 1000) = rhs cT)) ∧
    ∀ ε > 0, ∃ T₀, ∀ cT ≥ T₀, ∀ r, (200 ≤ r ∨ 1000 < r) → gx ((r - 1000) / 1000) = rhs cT →
      |r - 1000| < ε := by
  have hx : ∀ r : ℝ, (r - 1000) / 1000 * 1000 + 1000 = r := fun r => by ring
  refine ⟨fun cT hcT => ⟨?_, ?_⟩, ?_⟩
  · -- inner branch: x ∈ [−4/5, 0)
    have hcont : ContinuousOn gx (Icc (-(4 / 5)) 0) := by unfold gx; fun_prop
    obtain ⟨x, hx1, hx2⟩ := intermediate_value_Icc' (show -(4 / 5 : ℝ) ≤ 0 by norm_num) hcont
      ⟨by simp [gx]; exact (rhs_pos cT).le, rhs_le cT hcT⟩
    have hx0 : x ≠ 0 := by intro h; rw [h] at hx2; simp [gx] at hx2; exact (rhs_pos cT).ne' hx2.symm
    refine ⟨x * 1000 + 1000, ⟨by linarith [hx1.1], by
      have := lt_of_le_of_ne hx1.2 hx0; linarith, by
      rw [show (x * 1000 + 1000 - 1000) / 1000 = x by ring]; exact hx2⟩, ?_⟩
    rintro r ⟨hr1, hr2, hr3⟩
    have hm : (r - 1000) / 1000 ∈ Icc (-(4 / 5) : ℝ) 0 := ⟨by
      rw [le_div_iff₀ (by norm_num)]; linarith, by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith⟩
    have := gx_strictAntiOn.injOn hm hx1 (hr3.trans hx2.symm)
    linarith [hx r, this]
  · -- outer branch: x > 0
    have hcont : ContinuousOn gx (Icc 0 1) := by unfold gx; fun_prop
    have h1 : rhs cT ≤ gx 1 := by
      have := rhs_le cT hcT
      have h2 : gx (-(4 / 5)) ≤ gx 1 := by
        unfold gx; rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]
        have := Real.exp_le_exp.2 (show -(4 / 5 : ℝ) ≤ 1 by norm_num)
        nlinarith [Real.exp_pos (-(4 / 5 : ℝ))]
      linarith
    obtain ⟨x, hx1, hx2⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcont
      ⟨by simp [gx]; exact (rhs_pos cT).le, h1⟩
    have hx0 : x ≠ 0 := by intro h; rw [h] at hx2; simp [gx] at hx2; exact (rhs_pos cT).ne' hx2.symm
    have hxpos : 0 < x := lt_of_le_of_ne hx1.1 (Ne.symm hx0)
    refine ⟨x * 1000 + 1000, ⟨by linarith, by
      rw [show (x * 1000 + 1000 - 1000) / 1000 = x by ring]; exact hx2⟩, ?_⟩
    rintro r ⟨hr1, hr3⟩
    have hm : (r - 1000) / 1000 ∈ Ici (0 : ℝ) := by
      show 0 ≤ (r - 1000) / 1000; apply div_nonneg <;> linarith
    have := gx_strictMonoOn.injOn hm (show x ∈ Ici (0 : ℝ) from hxpos.le) (hr3.trans hx2.symm)
    linarith [hx r, this]
  · intro ε hε
    refine ⟨2000 * Real.log (1600 / ε), ?_⟩
    intro cT hcT r hr hsol
    set x := (r - 1000) / 1000 with hxdef
    have hrx : r - 1000 = 1000 * x := by rw [hxdef]; ring
    have hrhs : rhs cT ≤ ε / 2000 * Real.exp (-(4 / 5)) := by
      unfold rhs
      have : Real.exp (-(4 / 5) - cT / 2000) ≤ Real.exp (-(4 / 5) - Real.log (1600 / ε)) :=
        Real.exp_le_exp.2 (by linarith)
      rw [show Real.exp (-(4 / 5) - Real.log (1600 / ε)) = Real.exp (-(4 / 5)) / (1600 / ε) by
        rw [Real.exp_sub, Real.exp_log (by positivity)]] at this
      have e : Real.exp (-(4 / 5)) / (1600 / ε) = ε / 1600 * Real.exp (-(4 / 5)) := by
        field_simp
      rw [e] at this
      nlinarith [Real.exp_pos (-(4 / 5 : ℝ))]
    have hxge : -(4 / 5) ≤ x := by
      rcases hr with hr | hr
      · rw [hxdef, le_div_iff₀ (by norm_num)]; linarith
      · rw [hxdef]; have : 0 < (r - 1000) / 1000 := by apply div_pos <;> linarith
        linarith
    -- |x| ≤ e^{4/5} · rhs
    have hbound : |x| ≤ Real.exp (4 / 5) * rhs cT := by
      have h1 : |x| * Real.exp x = rhs cT := hsol
      have h2 : Real.exp (-(4 / 5)) ≤ Real.exp x := Real.exp_le_exp.2 hxge
      have h3 : |x| * Real.exp (-(4 / 5)) ≤ rhs cT := by
        rw [← h1]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 : Real.exp (4 / 5) * Real.exp (-(4 / 5)) = 1 := by
        rw [← Real.exp_add]; norm_num
      calc |x| = |x| * Real.exp (-(4 / 5)) * Real.exp (4 / 5) := by
            rw [mul_assoc, mul_comm (Real.exp _) (Real.exp _), h4, mul_one]
        _ ≤ rhs cT * Real.exp (4 / 5) := by gcongr
        _ = Real.exp (4 / 5) * rhs cT := by ring
    have h4 : Real.exp (4 / 5) * Real.exp (-(4 / 5)) = 1 := by rw [← Real.exp_add]; norm_num
    rw [hrx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    calc 1000 * |x| ≤ 1000 * (Real.exp (4 / 5) * rhs cT) := by gcongr
      _ ≤ 1000 * (Real.exp (4 / 5) * (ε / 2000 * Real.exp (-(4 / 5)))) := by
          gcongr
      _ = ε / 2 := by
          have : Real.exp (4 / 5) * (ε / 2000 * Real.exp (-(4 / 5))) = ε / 2000 := by
            rw [mul_left_comm, h4, mul_one]
          rw [this]; ring
      _ < ε := by linarith

/-- W6-8-7 (W6 L287–289 → new L291–293; CS L1020–1021), class B: r_in(0) = 200; no solution in
[200, 1000) for cT < 0; the outer solution strictly decreases as cT increases; and it exceeds
every K for cT small enough (r_out → ∞ as cT → −∞). "originates at emission … meets C at t = ∞"
is interpretive. -/
theorem W6_8_7 :
    gx ((200 - 1000) / 1000) = rhs 0 ∧
    (∀ cT < 0, ∀ r, 200 ≤ r → r < 1000 → gx ((r - 1000) / 1000) ≠ rhs cT) ∧
    (∀ cT₁ cT₂ r₁ r₂, cT₁ < cT₂ → 1000 < r₁ → 1000 < r₂ →
      gx ((r₁ - 1000) / 1000) = rhs cT₁ → gx ((r₂ - 1000) / 1000) = rhs cT₂ → r₂ < r₁) ∧
    (∀ K, ∃ T₁, ∀ cT ≤ T₁, ∀ r, 1000 < r → gx ((r - 1000) / 1000) = rhs cT → K < r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gx rhs; norm_num [abs_of_neg]
  · intro cT hcT r hr1 hr2 h
    have hm : (r - 1000) / 1000 ∈ Icc (-(4 / 5) : ℝ) 0 := ⟨by
      rw [le_div_iff₀ (by norm_num)]; linarith, by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith⟩
    have hle : gx ((r - 1000) / 1000) ≤ gx (-(4 / 5)) :=
      gx_strictAntiOn.antitoneOn ⟨le_refl _, by norm_num⟩ hm hm.1
    have hlt : gx (-(4 / 5)) < rhs cT := by
      have h0 : gx (-(4 / 5)) = rhs 0 := by unfold gx rhs; norm_num [abs_of_neg]
      rw [h0]; exact rhs_strictAnti hcT
    linarith
  · intro cT₁ cT₂ r₁ r₂ h12 hr1 hr2 hs1 hs2
    have hm1 : (r₁ - 1000) / 1000 ∈ Ici (0 : ℝ) := by
      show 0 ≤ (r₁ - 1000) / 1000; apply div_nonneg <;> linarith
    have hm2 : (r₂ - 1000) / 1000 ∈ Ici (0 : ℝ) := by
      show 0 ≤ (r₂ - 1000) / 1000; apply div_nonneg <;> linarith
    have hlt : gx ((r₂ - 1000) / 1000) < gx ((r₁ - 1000) / 1000) := by
      rw [hs1, hs2]; exact rhs_strictAnti h12
    have := (gx_strictMonoOn.lt_iff_lt hm2 hm1).1 hlt
    have : (r₂ - 1000) / 1000 < (r₁ - 1000) / 1000 := this
    linarith [div_lt_div_iff_of_pos_right (show (0:ℝ) < 1000 by norm_num) |>.1 this]
  · intro K
    set X := max (K / 1000) 1 with hX
    have hX1 : 1 ≤ X := le_max_right _ _
    have hXK : K / 1000 ≤ X := le_max_left _ _
    refine ⟨-2000 * (X + Real.log (X / (4 / 5)) + 1 + 4 / 5), ?_⟩
    intro cT hcT r hr hsol
    set x := (r - 1000) / 1000 with hxdef
    have hxpos : 0 < x := by rw [hxdef]; apply div_pos <;> linarith
    have hrhs : X * Real.exp X < rhs cT := by
      unfold rhs
      have hge : X + Real.log (X / (4 / 5)) + 1 ≤ -(4 / 5) - cT / 2000 := by linarith
      have := Real.exp_le_exp.2 hge
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)] at this
      have he1 : 1 < Real.exp 1 := by
        have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num); linarith
      have hXe : 0 < Real.exp X := Real.exp_pos X
      have : X * Real.exp X < 4 / 5 * (Real.exp X * (X / (4 / 5)) * Real.exp 1) := by
        have : 4 / 5 * (Real.exp X * (X / (4 / 5)) * Real.exp 1) = X * Real.exp X * Real.exp 1 := by
          field_simp
        rw [this]
        have : 0 < X * Real.exp X := by positivity
        nlinarith
      linarith [mul_le_mul_of_nonneg_left ‹Real.exp X * (X / (4 / 5)) * Real.exp 1 ≤
        Real.exp (-(4 / 5) - cT / 2000)› (by norm_num : (0:ℝ) ≤ 4 / 5)]
    have hxX : X < x := by
      by_contra hcon'
      have hcon : x ≤ X := not_lt.1 hcon'
      have hmono := gx_strictMonoOn.monotoneOn (show x ∈ Ici (0:ℝ) from hxpos.le)
        (show X ∈ Ici (0:ℝ) from by show (0:ℝ) ≤ X; linarith) hcon
      have : gx X = X * Real.exp X := by simp [gx, abs_of_nonneg (show (0:ℝ) ≤ X by linarith)]
      have hs : gx x = rhs cT := hsol
      linarith
    have : r = 1000 + 1000 * x := by rw [hxdef]; ring
    rw [this]
    have : K ≤ 1000 * X := by
      have := hXK; rw [div_le_iff₀ (by norm_num)] at this; linarith
    linarith

/-! ### W6 §§9–10 -/

/-- W6-9-2 (W6 L309–311 → new L313–315; CS L1033–1036), class A: with L = 1000, 1/f(2L) = √2 and
1/f(1001) = √1001 exactly; the printed 1.414 and 31.6 (𝓜_held = 𝓜_enc/f, CS-6-8). -/
theorem W6_9_2 :
    1 / Real.sqrt (1 - 1000 / 2000) = Real.sqrt 2 ∧ |Real.sqrt 2 - v_W6_9_2_2| < t_W6_9_2_2 ∧
      1 / Real.sqrt (1 - 1000 / 1001) = Real.sqrt 1001 ∧
      |Real.sqrt 1001 - v_W6_9_2_1001| < t_W6_9_2_1001 := by
  refine ⟨?_, W6_9_2_2, ?_, W6_9_2_1001⟩
  · rw [show (1 : ℝ) - 1000 / 2000 = 2⁻¹ by norm_num, Real.sqrt_inv]; simp
  · rw [show (1 : ℝ) - 1000 / 1001 = 1001⁻¹ by norm_num, Real.sqrt_inv]; simp

/-- W6-9-4 (W6 L315 → new L319; CS L1038), class A: 1 + z = 1/f (CS-4-5, receiver at infinity)
and, for e = 1, 1/γ = f (CS-5-1). -/
theorem W6_9_4 (f ν : ℝ) (hf : 0 < f) (hν : 0 < ν) : (ν / f) / (ν / 1) = 1 / f ∧ 1 / (1 / f) = f := by
  have := hf.ne'; have := hν.ne'
  constructor <;> field_simp

/-- W6-9-5 (W6 L319 → new L323; CS L1040), class A, P-CS-M2: e = f(2L) = 1/√2, the printed
0.70711; γ := e/f gives γf = e. ("retains … with z = 0 along its own fall" is interpretive.) -/
theorem W6_9_5 : |1 / Real.sqrt 2 - v_W6_9_5_n| < t_W6_9_5_n ∧ ∀ e f : ℝ, f ≠ 0 → e / f * f = e := by
  refine ⟨?_, fun e f hf => by field_simp⟩
  rw [one_div, ← Real.sqrt_inv]; exact W6_9_5_n

/-- W6-9-6 (W6 L319 → new L323; CS L1040), class B: the required force per unit rest-energy
reading G𝓜_enc/(r² f) diverges as r → L⁺ (computed, not demanded: contract B.5 item 5). -/
theorem W6_9_6 (G M c : ℝ) (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    Tendsto (fun r => G * M / (r ^ 2 * Real.sqrt (1 - 2 * G * M / c ^ 2 / r))) (𝓝[>] (2 * G * M / c ^ 2))
      atTop := by
  set L := 2 * G * M / c ^ 2 with hL
  have hL0 : 0 < L := by positivity
  have hnum : Tendsto (fun r : ℝ => G * M / r ^ 2) (𝓝[>] L) (𝓝 (G * M / L ^ 2)) := by
    have h : ContinuousAt (fun r : ℝ => G * M / r ^ 2) L :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hL0.ne')
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun r : ℝ => (Real.sqrt (1 - L / r))⁻¹) (𝓝[>] L) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt (fun r : ℝ => Real.sqrt (1 - L / r)) L :=
        (continuousAt_const.sub (continuousAt_const.div continuousAt_id hL0.ne')).sqrt
      have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi L))
      simpa [div_self hL0.ne'] using this
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Real.sqrt_pos.2 (Lemmas.one_sub_div_pos hL0 hr)
  have := hnum.pos_mul_atTop (by positivity) hden
  refine this.congr ?_
  intro r
  ring

/-- W6-10-2 (W6 L353 → new L357; CS L1061), class B, the first-order form (P-CS-M2): with K = U,
f₁ = 1, f₂ = exp(gh/c²) (d ln f = g dℓ/c² at constant g, CS-4-2), x = gh/c²:
U(f₂ − f₁) − Kgh/c² = O(x²), with constant 1 on |x| ≤ 1. -/
theorem W6_10_2 : ∃ C, ∀ U x : ℝ, |x| ≤ 1 → |U * (Real.exp x - 1) - U * x| ≤ C * |U| * x ^ 2 := by
  refine ⟨1, fun U x hx => ?_⟩
  have h := Real.abs_exp_sub_one_sub_id_le hx
  rw [show U * (Real.exp x - 1) - U * x = U * (Real.exp x - 1 - x) by ring, abs_mul, one_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg U)

/-- W6-10-2, the exact relation (class A after update 1; U.10; E-45 closed): in the gravity
paper's terms (RP L358–396), the way up from f₁ to f₂ costs (mc² + U)(f₂ − f₁), the way down
gives back (mc² + K)(f₂ − f₁), K = U; leaving U out of the way up yields U(f₂ − f₁) per turn. -/
theorem W6_10_2_exact (m c U K f₁ f₂ : ℝ) (hK : K = U) :
    (m * c ^ 2 + K) * (f₂ - f₁) - (m * c ^ 2 + U) * (f₂ - f₁) = 0 ∧
      (m * c ^ 2 + K) * (f₂ - f₁) - m * c ^ 2 * (f₂ - f₁) = U * (f₂ - f₁) := by
  subst hK; constructor <;> ring

/-- W6-10-3 (W6 L353–355 → new L357–359; CS L1061–1064), class A, P-CS-ACCT (UNTRACED): with
𝓜_enc = E_enc/c² and E_enc = E₁ + E₂ + U₁₂, 2G𝓜_enc/c² = 2G(E₁ + E₂ + U₁₂)/c⁴. -/
theorem W6_10_3 (G c E₁ E₂ U₁₂ : ℝ) (hc : 0 < c) :
    2 * G * ((E₁ + E₂ + U₁₂) / c ^ 2) / c ^ 2 = 2 * G * (E₁ + E₂ + U₁₂) / c ^ 4 := by
  field_simp

end GUT.Relay

/-! ### Axiom audit (generated by reports/scripts/add_print_axioms.py; do not edit) -/
#print axioms GUT.Relay.W6_6_1
#print axioms GUT.Relay.W6_6_2
#print axioms GUT.Relay.W6_6_3_identity
#print axioms GUT.Relay.W6_6_3
#print axioms GUT.Relay.W6_6_5
#print axioms GUT.Relay.W6_6_6
#print axioms GUT.Relay.W6_6_8
#print axioms GUT.Relay.W6_6_10
#print axioms GUT.Relay.W6_6_12
#print axioms GUT.Relay.W6_7_1
#print axioms GUT.Relay.W6_7_2
#print axioms GUT.Relay.W6_7_3
#print axioms GUT.Relay.H_hasDerivAt
#print axioms GUT.Relay.W6_7_4
#print axioms GUT.Relay.H_eval
#print axioms GUT.Relay.W6_7_5
#print axioms GUT.Relay.W6_7_6
#print axioms GUT.Relay.W6_7_7
#print axioms GUT.Relay.W6_8_1
#print axioms GUT.Relay.W6_8_2
#print axioms GUT.Relay.W6_8_3
#print axioms GUT.Relay.ker_real_integral
#print axioms GUT.Relay.ker_halfturn
#print axioms GUT.Relay.W6_8_4
#print axioms GUT.Relay.W6_8_5
#print axioms GUT.Relay.gx_strictAntiOn
#print axioms GUT.Relay.gx_strictMonoOn
#print axioms GUT.Relay.rhs_pos
#print axioms GUT.Relay.rhs_le
#print axioms GUT.Relay.rhs_strictAnti
#print axioms GUT.Relay.W6_8_6
#print axioms GUT.Relay.W6_8_7
#print axioms GUT.Relay.W6_9_2
#print axioms GUT.Relay.W6_9_4
#print axioms GUT.Relay.W6_9_5
#print axioms GUT.Relay.W6_9_6
#print axioms GUT.Relay.W6_10_2
#print axioms GUT.Relay.W6_10_2_exact
#print axioms GUT.Relay.W6_10_3
-- end of axiom audit
