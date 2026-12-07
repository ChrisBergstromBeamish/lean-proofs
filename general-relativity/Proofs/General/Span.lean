import Mathlib
import Proofs.General.Scale

/-!
# General/Span: the outcomes of a change span every direction of the parts' velocities

Module `Proofs.General.Span`, new in round 7 (LEAN-WRITER-7G, 7 December 2026;
`plan\ROUND7_WRITING_PLAN.md`, ROOT-G round 7, # 2 and # 3), beside `Proofs.General.AtOnce`. Imports
Mathlib and `Proofs.General.Scale` (`exists_across`, the one step of card R281 step 1 the proof calls).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section
prints the axioms of every theorem. No existing file of the root is changed by it.

* **`span_every_direction`** (register row R281, part (a); FROZEN.json row index 435; WRITE from card
  `proof_cards\R281_SPAN.md`, part (a); derivation `docs\gr-doc5-at-once\derive\DERIVE-SPAN.md`,
  CHECKED AND FIXED), with the definitions frozen with it: `eps`, `vel`, `shell`.
* **`span_confined_two_parts`** (register row R281, part (b); FROZEN.json row index 436; the same card,
  part (b)).
* The steps of the two proofs, each a lemma of mathematics: the own energy `eps` (`eps_sq`, `eps_pos`,
  `mul_norm_lt_eps`, `eps_eq_of_sq`, `eps_congr_norm`, `eps_lt_of_norm_lt`); circles on a sphere
  (`circ`, `norm_sq_orth`, `norm_eq_of_sq_eq`, `norm_eq_of_sq_eq'`, `norm_circ`, `circ_sub`,
  `norm_circ_sub_le`, `exists_circ`, `exists_across_norm`); polynomial functions of one real variable
  (`IsPolyFn`, `IsPolyFn.add`, `IsPolyFn.mul`, `IsPolyFn.eq_zero_of_infinite`, `isPolyFn_aff_circ`,
  `isPolyFn_prod_circ`); the identity along circles (`circle_ext`, `sphere_ext`) and the span of an open
  part of a sphere (`sphere_patch_span`); the change of readings along the velocity of a pair (`fwd`,
  `norm_sq_add_smul`, `boost_pos`, `fwd_eps`, `inv_boost`); two parts (`pair_zero`, `pair_moving`, card
  step 5 and 6, Lemma S2); changes of two parts inside the conserved set (`sum_update_univ`,
  `sum_update_two`, `pair_update_mem`, `pair_hconst`); a point of the open part with a good pair
  (`exists_vel_ne`, `exists_good_pair`).

Premises (FROZEN.json rows 435 and 436): SA-5 (special relativity at a place, IMPORT reduced to its
anchors) in `eps`, `vel`, and in the change of readings `fwd`; the conserved set `shell` (DERIVED from
A3.4 and A3.1 with D7 of Document 5); COL-OPEN (a hypothesis on the options Granularity provides; new
against Document 5's COL, C3) as `hopen`; `pb` the state before (DEFINITION). Every premise is a
hypothesis or a definition of the statement; the proofs add none.

Physics item 8 (DERIVE-SPAN section 7; the comparison side's premise is IMPORT, never a premise
here). The premise under test, on Document 5's comparison side: what acts on a body at a moment is
fixed by what the other bodies were a light-time earlier (a change has a front at the speed of
light). Document 5's Corollary A1 (what acts at a moment is −∇𝒰 of the arrangement at that
moment) and Theorem B2 (under a delayed law, no body acts on another through the potential energy)
rested on H4, the full span, in the exact instances checked. `span_every_direction` carries H4 for
every body of its class (every body whose momentum is not zero, and every body of three or more
parts), on SA-5 and COL-OPEN; `span_confined_two_parts` carries, exactly, the one class where it
fails. COL-OPEN is a hypothesis Document 5's COL does not hold (CHECK-HOLD-G correction R281-3):
where H4's rows cite these theorems, it joins their premise table. Bridge: SA-5 at a place is
special relativity's own kinematics, and the span is a property of that kinematics on the
conserved set (no general relativity enters). The observation that could decide (Document 5's):
whether a body's motion responds to a change of a distant body (a decay, the Collapse) before light
could cross between them, at the level of what acts on it; none on file. The burden is on the
premise; agreement with established physics is never a result.

The statements and the three definitions are the texts frozen in `plan\FROZEN.json`, byte for byte,
from `gemini_scratch\freeze_prep_7\FP7_R281.lean` (lines 19 to 51), where they stand in the context
`open Module` and `variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
[FiniteDimensional ℝ E]`, as here.
-/

-- The frozen context's `variable` line carries `[FiniteDimensional ℝ E]`, which some steps of
-- mathematics below do not use.
set_option linter.unusedSectionVars false

namespace Proofs.General.Span

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A part's own energy, √(C²‖p‖² + μ²C⁴) (SA-5, special relativity at a place, IMPORT reduced to
its anchors; FROZEN.json rows 435 and 436, definition `eps`). -/
noncomputable def eps (C μ : ℝ) (p : E) : ℝ := Real.sqrt (C ^ 2 * ‖p‖ ^ 2 + μ ^ 2 * C ^ 4)

/-- The parts' velocities, C²p/ε (SA-5; FROZEN.json rows 435 and 436, definition `vel`). -/
noncomputable def vel {n : ℕ} (C : ℝ) (μ : Fin n → ℝ) (p : Fin n → E) : Fin n → E :=
  fun a => (C ^ 2 / eps C (μ a) (p a)) • p a

/-- The conserved set of the change: the parts' momenta add to `P` and their own energies to `Etot`
(DERIVED from A3.4 and A3.1 with D7 of Document 5; FROZEN.json rows 435 and 436, definition
`shell`). -/
def shell {n : ℕ} (C : ℝ) (μ : Fin n → ℝ) (P : E) (Etot : ℝ) : Set (Fin n → E) :=
  {p | ∑ a, p a = P ∧ ∑ a, eps C (μ a) (p a) = Etot}

section epsFacts

variable {C μ : ℝ}

/-- A step of card R281 (mathematics): `eps C μ p ^ 2 = C²‖p‖² + μ²C⁴`. -/
lemma eps_sq (C μ : ℝ) (p : E) : eps C μ p ^ 2 = C ^ 2 * ‖p‖ ^ 2 + μ ^ 2 * C ^ 4 := by
  unfold eps
  rw [Real.sq_sqrt (by positivity)]

/-- A step of card R281 (mathematics): for `C > 0` and `μ > 0` the own energy is positive. -/
lemma eps_pos (hC : 0 < C) (hμ : 0 < μ) (p : E) : 0 < eps C μ p := by
  unfold eps
  apply Real.sqrt_pos.2
  have : 0 < μ ^ 2 * C ^ 4 := by positivity
  nlinarith [sq_nonneg (C * ‖p‖)]

/-- A step of card R281 (mathematics): for `C > 0` and `μ > 0`, `C‖p‖ < eps C μ p` (every velocity
`C²p/ε` is below `C` in size). -/
lemma mul_norm_lt_eps (hC : 0 < C) (hμ : 0 < μ) (p : E) : C * ‖p‖ < eps C μ p := by
  have h1 := eps_sq C μ p
  have h2 := eps_pos hC hμ p
  have h3 : 0 < μ ^ 2 * C ^ 4 := by positivity
  nlinarith [norm_nonneg p, mul_nonneg hC.le (norm_nonneg p)]

/-- A step of card R281 (mathematics): a number `X ≥ 0` with `X² = C²‖p‖² + μ²C⁴` is `eps C μ p`. -/
lemma eps_eq_of_sq {X : ℝ} (hX : 0 ≤ X) (p : E) (h : X ^ 2 = C ^ 2 * ‖p‖ ^ 2 + μ ^ 2 * C ^ 4) :
    eps C μ p = X := by
  unfold eps
  rw [← h, Real.sqrt_sq hX]

/-- A step of card R281 (mathematics): the own energy depends on the momentum through its size only. -/
lemma eps_congr_norm (C μ : ℝ) {p p' : E} (h : ‖p‖ = ‖p'‖) : eps C μ p = eps C μ p' := by
  unfold eps; rw [h]

/-- A step of card R281 (mathematics; part (b), pseudo code 1): for `C > 0`, the own energy rises
strictly with the size of the momentum. -/
lemma eps_lt_of_norm_lt (hC : 0 < C) {p p' : E} (h : ‖p‖ < ‖p'‖) : eps C μ p < eps C μ p' := by
  unfold eps
  apply Real.sqrt_lt_sqrt (by positivity)
  have : ‖p‖ ^ 2 < ‖p'‖ ^ 2 := by
    have := norm_nonneg p
    nlinarith
  have : 0 < C ^ 2 := by positivity
  nlinarith

end epsFacts

/-- A point of the circle through `zb` along `w`: `((1 − t²)/(1 + t²))·zb + (2t/(1 + t²))·w`
(mathematics: the rational parameter of a circle; with `w` across `zb` and `‖w‖ = ‖zb‖` it stays on
the sphere of radius `‖zb‖`). -/
noncomputable def circ (zb w : E) (t : ℝ) : E :=
  ((1 - t ^ 2) / (1 + t ^ 2)) • zb + (2 * t / (1 + t ^ 2)) • w

/-- A step of card R281 (mathematics): `‖a·u + b·w‖² = a²‖u‖² + b²‖w‖²` when `u` and `w` are across
each other. -/
lemma norm_sq_orth (a b : ℝ) {u w : E} (h : inner ℝ u w = 0) :
    ‖a • u + b • w‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- A step of card R281 (mathematics): equal squares of sizes give equal sizes. -/
lemma norm_eq_of_sq_eq {u v : E} (h : ‖u‖ ^ 2 = ‖v‖ ^ 2) : ‖u‖ = ‖v‖ := by
  have := norm_nonneg u
  have := norm_nonneg v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ + ‖v‖)]

/-- A step of card R281 (mathematics): `‖u‖² = q²` with `q ≥ 0` gives `‖u‖ = q`. -/
lemma norm_eq_of_sq_eq' {u : E} {q : ℝ} (hq : 0 ≤ q) (h : ‖u‖ ^ 2 = q ^ 2) : ‖u‖ = q := by
  have := norm_nonneg u
  nlinarith [sq_nonneg (‖u‖ - q), sq_nonneg (‖u‖ + q)]

/-- A step of card R281 (mathematics): with `w` across `zb` and `‖w‖ = ‖zb‖`, every point `circ zb w t`
lies on the sphere of radius `‖zb‖`. -/
lemma norm_circ {zb w : E} (hw : inner ℝ zb w = 0) (hn : ‖w‖ = ‖zb‖) (t : ℝ) :
    ‖circ zb w t‖ = ‖zb‖ := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h := norm_sq_orth ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) hw
  rw [hn] at h
  apply norm_eq_of_sq_eq
  unfold circ; rw [h]; field_simp; ring

/-- A step of card R281 (mathematics): `circ zb w t − zb = (−2t²/(1 + t²))·zb + (2t/(1 + t²))·w`. -/
lemma circ_sub (zb w : E) (t : ℝ) :
    circ zb w t - zb = (-(2 * t ^ 2) / (1 + t ^ 2)) • zb + (2 * t / (1 + t ^ 2)) • w := by
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  unfold circ
  have : (1 - t ^ 2) / (1 + t ^ 2) = 1 + (-(2 * t ^ 2) / (1 + t ^ 2)) := by field_simp; ring
  rw [this, add_smul, one_smul]
  abel

/-- A step of card R281 (mathematics): with `w` across `zb` and `‖w‖ = ‖zb‖`,
`‖circ zb w t − zb‖ ≤ 2|t|‖zb‖` (small parameters give points near `zb`). -/
lemma norm_circ_sub_le {zb w : E} (hw : inner ℝ zb w = 0) (hn : ‖w‖ = ‖zb‖) (t : ℝ) :
    ‖circ zb w t - zb‖ ≤ 2 * |t| * ‖zb‖ := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [circ_sub]
  have h := norm_sq_orth (-(2 * t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) hw
  rw [hn] at h
  have h2 : ‖(-(2 * t ^ 2) / (1 + t ^ 2)) • zb + (2 * t / (1 + t ^ 2)) • w‖ ^ 2
      ≤ (2 * |t| * ‖zb‖) ^ 2 := by
    rw [h, mul_pow, mul_pow, sq_abs]
    have e : (-(2 * t ^ 2) / (1 + t ^ 2)) ^ 2 * ‖zb‖ ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 * ‖zb‖ ^ 2
        = 4 * t ^ 2 * ‖zb‖ ^ 2 / (1 + t ^ 2) := by field_simp; ring
    rw [e, div_le_iff₀ h1]
    have h4 : 0 ≤ t ^ 2 * t ^ 2 * ‖zb‖ ^ 2 := by positivity
    nlinarith
  have h3 : 0 ≤ 2 * |t| * ‖zb‖ := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h3 (by norm_num)).1 h2

/-! ## Polynomial functions of one real variable -/

/-- `f` is a polynomial function of one real variable (mathematics; the tool of card R281 steps 3 and 6,
`Polynomial.eq_zero_of_infinite_isRoot`). -/
def IsPolyFn (f : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, ∀ t, f t = P.eval t

/-- A step of card R281 (mathematics): a sum of polynomial functions is one. -/
lemma IsPolyFn.add {f g : ℝ → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun t => f t + g t) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun t => by simp [hP, hQ]⟩

/-- A step of card R281 (mathematics): a product of polynomial functions is one. -/
lemma IsPolyFn.mul {f g : ℝ → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun t => f t * g t) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun t => by simp [hP, hQ]⟩

/-- A step of card R281, step 6 (mathematics): a polynomial function that vanishes on an infinite set
vanishes everywhere (Mathlib `Polynomial.eq_zero_of_infinite_isRoot`, Algebra/Polynomial/Roots.lean). -/
lemma IsPolyFn.eq_zero_of_infinite {f : ℝ → ℝ} (hf : IsPolyFn f) {S : Set ℝ} (hS : S.Infinite)
    (h : ∀ t ∈ S, f t = 0) (t : ℝ) : f t = 0 := by
  obtain ⟨P, hP⟩ := hf
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hS.mono fun s hs => ?_
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← hP]
    exact h s hs
  rw [hP, hP0, Polynomial.eval_zero]

/-! ## Affine functions along a circle -/

/-- A step of card R281, step 3 (mathematics): along a circle `circ zb w`, `(1 + t²)·(ℓ(circ zb w t) + c)`
is a polynomial function of `t`, for every linear `ℓ` and every constant `c`. -/
lemma isPolyFn_aff_circ (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (zb w : E) :
    IsPolyFn (fun t => (1 + t ^ 2) * (ℓ (circ zb w t) + c)) := by
  refine ⟨Polynomial.C (ℓ zb) * (1 - Polynomial.X ^ 2) + Polynomial.C (2 * ℓ w) * Polynomial.X
    + Polynomial.C c * (1 + Polynomial.X ^ 2), fun t => ?_⟩
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  simp only [circ, map_add, map_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]
  field_simp

/-- A step of card R281, step 3 (mathematics): along a circle, `(1 + t²)²` times a product of two affine
functions of the point is a polynomial function of `t`. -/
lemma isPolyFn_prod_circ (ℓ ℓ' : E →ₗ[ℝ] ℝ) (c c' : ℝ) (zb w : E) :
    IsPolyFn (fun t => (1 + t ^ 2) ^ 2 * ((ℓ (circ zb w t) + c) * (ℓ' (circ zb w t) + c'))) := by
  have := (isPolyFn_aff_circ ℓ c zb w).mul (isPolyFn_aff_circ ℓ' c' zb w)
  obtain ⟨P, hP⟩ := this
  exact ⟨P, fun t => by rw [← hP]; ring⟩

/-! ## The circle through two points of a sphere -/

/-- A step of card R281, step 3 (mathematics): every point `z ≠ ±zb` of the sphere of radius `‖zb‖` lies
on a circle `circ zb w` with `w` across `zb` and `‖w‖ = ‖zb‖`. -/
lemma exists_circ {zb z : E} (hzb : zb ≠ 0) (hz : ‖z‖ = ‖zb‖) (h1 : z ≠ zb) (h2 : z ≠ -zb) :
    ∃ w : E, ∃ t : ℝ, inner ℝ zb w = 0 ∧ ‖w‖ = ‖zb‖ ∧ circ zb w t = z := by
  set q := ‖zb‖ with hq
  have hq0 : 0 < q := norm_pos_iff.2 hzb
  set a := inner ℝ z zb with ha
  have hzz : inner ℝ z z = q ^ 2 := by rw [real_inner_self_eq_norm_sq, hz]
  have hbb : inner ℝ zb zb = q ^ 2 := by rw [real_inner_self_eq_norm_sq]
  have hd1 : ‖z - zb‖ ^ 2 = 2 * q ^ 2 - 2 * a := by
    rw [norm_sub_sq_real, hz]; ring
  have hd2 : ‖z + zb‖ ^ 2 = 2 * q ^ 2 + 2 * a := by
    rw [norm_add_sq_real, hz]; ring
  have ha1 : a < q ^ 2 := by
    have : 0 < ‖z - zb‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
    nlinarith
  have ha2 : -q ^ 2 < a := by
    have : 0 < ‖z + zb‖ := norm_pos_iff.2 (fun h => h2 (eq_neg_of_add_eq_zero_left h))
    nlinarith
  have hqa : 0 < q ^ 2 + a := by linarith
  have hqa' : 0 < q ^ 2 - a := by linarith
  set t := Real.sqrt ((q ^ 2 - a) / (q ^ 2 + a)) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hqa' hqa)
  have ht2 : t ^ 2 = (q ^ 2 - a) / (q ^ 2 + a) := Real.sq_sqrt (div_pos hqa' hqa).le
  set k := 1 / ((q ^ 2 + a) * t) with hk
  refine ⟨k • (q ^ 2 • z - a • zb), t, ?_, ?_, ?_⟩
  · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm, hbb]
    ring
  · apply norm_eq_of_sq_eq
    rw [norm_smul, mul_pow, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hz]
    rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, hk]
    rw [show inner ℝ z zb = a from rfl]
    field_simp
    rw [ht2]
    field_simp
    ring
  · unfold circ
    have e1 : (1 + t ^ 2) = 2 * q ^ 2 / (q ^ 2 + a) := by rw [ht2]; field_simp; ring
    have e2 : (1 - t ^ 2) = 2 * a / (q ^ 2 + a) := by rw [ht2]; field_simp; ring
    rw [e1, e2, smul_smul, smul_sub, smul_smul, smul_smul]
    have c1 : 2 * t / (2 * q ^ 2 / (q ^ 2 + a)) * k * q ^ 2 = 1 := by
      rw [hk]; field_simp
    have c2 : 2 * t / (2 * q ^ 2 / (q ^ 2 + a)) * k * a =
        2 * a / (q ^ 2 + a) / (2 * q ^ 2 / (q ^ 2 + a)) := by
      rw [hk]; field_simp
    rw [c1, c2, one_smul]
    abel

/-- A step of card R281, step 3 (mathematics): **the identity along circles.** If `R` is, along every
circle `circ zb w`, a polynomial function after the factor `(1 + t²)²`, and `R` vanishes on the part
of the sphere of radius `‖zb‖` within `η > 0` of `zb`, then `R` vanishes at every point of that
sphere except perhaps `−zb`. (The one-variable identity theorem of the card's step 3, in its
polynomial form.) -/
lemma circle_ext {R : E → ℝ}
    (hR : ∀ zb w : E, IsPolyFn (fun t => (1 + t ^ 2) ^ 2 * R (circ zb w t)))
    {zb : E} (hzb : zb ≠ 0) {η : ℝ} (hη : 0 < η)
    (hloc : ∀ z, ‖z‖ = ‖zb‖ → ‖z - zb‖ < η → R z = 0) :
    ∀ z, ‖z‖ = ‖zb‖ → z ≠ -zb → R z = 0 := by
  intro z hz hne
  by_cases hzz : z = zb
  · subst hzz; exact hloc _ rfl (by simpa using hη)
  obtain ⟨w, t, hw, hwn, hct⟩ := exists_circ hzb hz hzz hne
  have hq0 : 0 < ‖zb‖ := norm_pos_iff.2 hzb
  set r := η / (4 * ‖zb‖) with hr
  have hr0 : 0 < r := by positivity
  have hsmall : ∀ s ∈ Set.Ioo (-r) r, (1 + s ^ 2) ^ 2 * R (circ zb w s) = 0 := by
    intro s hs
    have hs' : |s| < r := abs_lt.2 ⟨hs.1, hs.2⟩
    have hlt : 2 * |s| * ‖zb‖ < η := by
      have : 2 * |s| * ‖zb‖ < 2 * r * ‖zb‖ := by nlinarith [abs_nonneg s]
      calc 2 * |s| * ‖zb‖ < 2 * r * ‖zb‖ := this
        _ = η / 2 := by rw [hr]; field_simp; ring
        _ < η := by linarith
    rw [hloc _ (norm_circ hw hwn s) (lt_of_le_of_lt (norm_circ_sub_le hw hwn s) hlt), mul_zero]
  have hall := (hR zb w).eq_zero_of_infinite (Set.Ioo_infinite (by linarith)) hsmall t
  rw [hct] at hall
  have : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.1 hall).resolve_left this

/-- A step of card R281, step 5 (mathematics): in two or more distance coordinates, a vector across `v`
of every size `q ≥ 0` (from `exists_across`, `Proofs.General.Scale`). -/
lemma exists_across_norm (hd : 2 ≤ finrank ℝ E) (v : E) {q : ℝ} (hq : 0 ≤ q) :
    ∃ w : E, inner ℝ v w = 0 ∧ ‖w‖ = q := by
  obtain ⟨w', hw'0, hw'⟩ := Proofs.General.Scale.exists_across hd v
  have hn : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
  refine ⟨(q / ‖w'‖) • w', ?_, ?_⟩
  · rw [real_inner_smul_right, hw', mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp

/-- A step of card R281, step 3 (mathematics): **the identity on the whole sphere.** As `circle_ext`, in
two or more distance coordinates, with the conclusion at every point of the sphere (`circle_ext`
twice: from `zb`, then from a point across `zb`). -/
lemma sphere_ext (hd : 2 ≤ finrank ℝ E) {R : E → ℝ}
    (hR : ∀ zb w : E, IsPolyFn (fun t => (1 + t ^ 2) ^ 2 * R (circ zb w t)))
    {zb : E} (hzb : zb ≠ 0) {η : ℝ} (hη : 0 < η)
    (hloc : ∀ z, ‖z‖ = ‖zb‖ → ‖z - zb‖ < η → R z = 0) :
    ∀ z, ‖z‖ = ‖zb‖ → R z = 0 := by
  have h1 := circle_ext hR hzb hη hloc
  obtain ⟨z1, hz1, hz1n⟩ := exists_across_norm hd zb (norm_nonneg zb)
  have hq0 : 0 < ‖zb‖ := norm_pos_iff.2 hzb
  have hz10 : z1 ≠ 0 := by intro h; rw [h, norm_zero] at hz1n; linarith
  have hsum : 0 < ‖z1 + zb‖ := by
    apply norm_pos_iff.2
    intro h
    have : inner ℝ zb (z1 + zb) = 0 := by rw [h, inner_zero_right]
    rw [inner_add_right, hz1, zero_add, real_inner_self_eq_norm_sq] at this
    nlinarith
  have h2 := circle_ext hR hz10 hsum (fun z hz hzn => by
    apply h1 z (by rw [hz, hz1n]) ?_
    intro hzz
    rw [hzz, show -zb - z1 = -(z1 + zb) by abel, norm_neg] at hzn
    exact lt_irrefl _ hzn)
  intro z hz
  by_cases hne : z = -zb
  · apply h2 z (by rw [hz, hz1n]) ?_
    intro h
    rw [hne] at h
    have : zb = z1 := by simpa using h
    rw [this] at hz1
    rw [real_inner_self_eq_norm_sq] at hz1
    nlinarith
  · exact h1 z hz hne

/-! ## The open part of a sphere spans every direction -/

/-- A step of card R281, part (b) pseudo code 3 and step 5 (mathematics): in two or more distance
coordinates, for every `z0 ≠ 0` and every `η > 0`, the differences `z − z0` over the points `z` of the
sphere of radius `‖z0‖` within `η` of `z0` span every direction (an open part of the sphere spans
`E`). -/
lemma sphere_patch_span (hd : 2 ≤ finrank ℝ E) {z0 : E} (hz0 : z0 ≠ 0) {η : ℝ} (hη : 0 < η)
    (x : E) :
    x ∈ Submodule.span ℝ ((fun z => z - z0) '' {z | ‖z‖ = ‖z0‖ ∧ ‖z - z0‖ < η}) := by
  set S := Submodule.span ℝ ((fun z => z - z0) '' {z | ‖z‖ = ‖z0‖ ∧ ‖z - z0‖ < η})
  set q := ‖z0‖ with hq
  have hq0 : 0 < q := norm_pos_iff.2 hz0
  set t := η / (4 * q) with ht
  have ht0 : 0 < t := by positivity
  have h1t : (1 + t ^ 2) ≠ 0 := by positivity
  have hmem : ∀ w, inner ℝ z0 w = 0 → ‖w‖ = q → ∀ s, |s| ≤ t → circ z0 w s - z0 ∈ S := by
    intro w hw hwn s hs
    apply Submodule.subset_span
    refine ⟨circ z0 w s, ⟨norm_circ hw hwn s, ?_⟩, rfl⟩
    calc ‖circ z0 w s - z0‖ ≤ 2 * |s| * q := norm_circ_sub_le hw hwn s
      _ ≤ 2 * t * q := by nlinarith [abs_nonneg s]
      _ = η / 2 := by rw [ht]; field_simp; ring
      _ < η := by linarith
  have hw_in : ∀ w, inner ℝ z0 w = 0 → ‖w‖ = q → w ∈ S ∧ z0 ∈ S := by
    intro w hw hwn
    have hp := hmem w hw hwn t (by rw [abs_of_pos ht0])
    have hm := hmem w hw hwn (-t) (by rw [abs_neg, abs_of_pos ht0])
    rw [circ_sub] at hp hm
    constructor
    · have hd' := S.sub_mem hp hm
      have e : ((-(2 * t ^ 2) / (1 + t ^ 2)) • z0 + (2 * t / (1 + t ^ 2)) • w) -
          ((-(2 * (-t) ^ 2) / (1 + (-t) ^ 2)) • z0 + (2 * (-t) / (1 + (-t) ^ 2)) • w) =
          (4 * t / (1 + t ^ 2)) • w := by
        rw [neg_sq]; module
      rw [e] at hd'
      have := S.smul_mem ((1 + t ^ 2) / (4 * t)) hd'
      rwa [smul_smul, show (1 + t ^ 2) / (4 * t) * (4 * t / (1 + t ^ 2)) = 1 by field_simp,
        one_smul] at this
    · have hs' := S.add_mem hp hm
      have e : ((-(2 * t ^ 2) / (1 + t ^ 2)) • z0 + (2 * t / (1 + t ^ 2)) • w) +
          ((-(2 * (-t) ^ 2) / (1 + (-t) ^ 2)) • z0 + (2 * (-t) / (1 + (-t) ^ 2)) • w) =
          (-(4 * t ^ 2) / (1 + t ^ 2)) • z0 := by
        rw [neg_sq]; module
      rw [e] at hs'
      have := S.smul_mem (-(1 + t ^ 2) / (4 * t ^ 2)) hs'
      rwa [smul_smul, show -(1 + t ^ 2) / (4 * t ^ 2) * (-(4 * t ^ 2) / (1 + t ^ 2)) = 1 by
        field_simp, one_smul] at this
  obtain ⟨w0, hw0, hw0n⟩ := exists_across_norm hd z0 hq0.le
  have hz0S : z0 ∈ S := (hw_in w0 hw0 hw0n).2
  have horth : ∀ y, inner ℝ z0 y = 0 → y ∈ S := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact S.zero_mem
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hw := (hw_in ((q / ‖y‖) • y) (by rw [real_inner_smul_right, hy, mul_zero])
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp)).1
    have := S.smul_mem (‖y‖ / q) hw
    rwa [smul_smul, show ‖y‖ / q * (q / ‖y‖) = 1 by field_simp, one_smul] at this
  have hx : x = (inner ℝ z0 x / q ^ 2) • z0 + (x - (inner ℝ z0 x / q ^ 2) • z0) := by abel
  rw [hx]
  refine S.add_mem (S.smul_mem _ hz0S) (horth _ ?_)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hq]
  field_simp
  ring

/-! ## The change of readings along the velocity of a pair (SA-5) -/

/-- The change of readings (SA-5) from the reading in which a pair's momentum is zero to the frame of
the calculation: a part with momentum `z` and own energy `s` there has momentum
`z + (C²⟨Q, z⟩/(es(e + es)) + s/es)·Q` here, for a pair of momentum `Q` and own energy `e`, with
`es = √(e² − C²‖Q‖²)` (card R281 step 5, "the change of readings along V", written without `V̂`, so
that it holds at `Q = 0` too). -/
noncomputable def fwd (C e es : ℝ) (Q z : E) (s : ℝ) : E :=
  z + (C ^ 2 * inner ℝ Q z / (es * (e + es)) + s / es) • Q

/-- A step of card R281, step 5 (mathematics): `‖z + κ·Q‖² = ‖z‖² + 2κ⟨Q, z⟩ + κ²‖Q‖²`. -/
lemma norm_sq_add_smul (z Q : E) (κ : ℝ) :
    ‖z + κ • Q‖ ^ 2 = ‖z‖ ^ 2 + 2 * κ * inner ℝ Q z + κ ^ 2 * ‖Q‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm Q z]
  ring

/-- A step of card R281, step 5 (mathematics): with `es² = e² − C²‖Q‖²`, `es > 0`,
`s² = C²‖z‖² + m²C⁴`, `s > 0`, `m > 0`: `e·s − C²|⟨Q, z⟩| > 0` (the own energies after the change
of readings are positive). -/
lemma boost_pos {C m e es s : ℝ} {Q z : E} (hC : 0 < C) (hm : 0 < m) (he : 0 < e)
    (hes : 0 < es) (hrel : es ^ 2 = e ^ 2 - C ^ 2 * ‖Q‖ ^ 2) (hs : 0 < s)
    (hs2 : s ^ 2 = C ^ 2 * ‖z‖ ^ 2 + m ^ 2 * C ^ 4) :
    0 < e * s - C ^ 2 * |inner ℝ Q z| := by
  have h1 : C * ‖z‖ < s := by
    apply lt_of_pow_lt_pow_left₀ 2 hs.le
    have : 0 < m ^ 2 * C ^ 4 := by positivity
    nlinarith
  have h2 : C * ‖Q‖ < e := by
    apply lt_of_pow_lt_pow_left₀ 2 he.le
    have : 0 < es ^ 2 := by positivity
    nlinarith
  have h3 : |inner ℝ Q z| ≤ ‖Q‖ * ‖z‖ := abs_real_inner_le_norm Q z
  have h4 : (C * ‖Q‖) * (C * ‖z‖) < e * s :=
    mul_lt_mul'' h2 h1 (by positivity) (by positivity)
  have h5 : C ^ 2 * |inner ℝ Q z| ≤ (C * ‖Q‖) * (C * ‖z‖) := by
    have : 0 ≤ C ^ 2 := by positivity
    nlinarith
  linarith

/-- A step of card R281, step 5 (SA-5, mathematics): the change of readings keeps each part's rest
amount: the own energy of `fwd C e es Q z s` is `(e·s + C²⟨Q, z⟩)/es` (card: "prove it lies on the
shell (algebra with `Real.sqrt`)"). -/
lemma fwd_eps {C m e es s : ℝ} {Q z : E} (hC : 0 < C) (hm : 0 < m) (he : 0 < e) (hes : 0 < es)
    (hrel : es ^ 2 = e ^ 2 - C ^ 2 * ‖Q‖ ^ 2) (hs : 0 < s)
    (hs2 : s ^ 2 = C ^ 2 * ‖z‖ ^ 2 + m ^ 2 * C ^ 4) :
    eps C m (fwd C e es Q z s) = (e * s + C ^ 2 * inner ℝ Q z) / es := by
  have hp := boost_pos hC hm he hes hrel hs hs2
  have hpos : 0 < e * s + C ^ 2 * inner ℝ Q z := by
    have := neg_abs_le (inner ℝ Q z)
    have : 0 ≤ C ^ 2 := by positivity
    nlinarith
  apply eps_eq_of_sq (div_nonneg hpos.le hes.le)
  unfold fwd
  rw [norm_sq_add_smul]
  have hes0 : es ≠ 0 := hes.ne'
  have hee : e + es ≠ 0 := by positivity
  set a := inner ℝ Q z
  set κ := C ^ 2 * a / (es * (e + es)) + s / es with hκ
  have key : ((e * s + C ^ 2 * a) / es) ^ 2 =
      s ^ 2 + 2 * C ^ 2 * κ * a + κ ^ 2 * (e ^ 2 - es ^ 2) := by
    rw [hκ]; field_simp; ring
  rw [key]
  linear_combination hs2 - κ ^ 2 * hrel

/-- A step of card R281, step 5 (SA-5, mathematics): the inverse change of readings. For a part with
momentum `x`, the momentum `z = x + (C²⟨Q, x⟩/(es(e + es)) − ε/es)·Q` and own energy
`s = (e·ε − C²⟨Q, x⟩)/es` where the pair's momentum is zero satisfy `s > 0`,
`s² = C²‖z‖² + m²C⁴` and `fwd C e es Q z s = x`. -/
lemma inv_boost {C m e es : ℝ} {Q : E} (hC : 0 < C) (hm : 0 < m) (he : 0 < e) (hes : 0 < es)
    (hrel : es ^ 2 = e ^ 2 - C ^ 2 * ‖Q‖ ^ 2) (x : E) {z : E}
    (hz : z = x + (C ^ 2 * inner ℝ Q x / (es * (e + es)) - eps C m x / es) • Q) {s : ℝ}
    (hs : s = (e * eps C m x - C ^ 2 * inner ℝ Q x) / es) :
    0 < s ∧ s ^ 2 = C ^ 2 * ‖z‖ ^ 2 + m ^ 2 * C ^ 4 ∧ fwd C e es Q z s = x := by
  have hes0 : es ≠ 0 := hes.ne'
  have hee : e + es ≠ 0 := by positivity
  have hε2 : eps C m x ^ 2 = C ^ 2 * ‖x‖ ^ 2 + m ^ 2 * C ^ 4 := eps_sq C m x
  have hε0 : 0 < eps C m x := eps_pos hC hm x
  have hp := boost_pos hC hm he hes hrel hε0 hε2
  set ε := eps C m x with hε
  set b := inner ℝ Q x with hb
  set κ := C ^ 2 * b / (es * (e + es)) - ε / es with hκ
  have hpos : 0 < e * ε - C ^ 2 * b := by
    have := le_abs_self b
    have : 0 ≤ C ^ 2 := by positivity
    nlinarith
  have hs0 : 0 < s := by rw [hs]; positivity
  have hzn : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * κ * b + κ ^ 2 * ‖Q‖ ^ 2 := by rw [hz, norm_sq_add_smul]
  refine ⟨hs0, ?_, ?_⟩
  · have key : s ^ 2 = ε ^ 2 + 2 * C ^ 2 * κ * b + κ ^ 2 * (e ^ 2 - es ^ 2) := by
      rw [hs, hκ]; field_simp; ring
    rw [hzn, key]
    linear_combination hε2 - κ ^ 2 * hrel
  · have hQz : C ^ 2 * inner ℝ Q z = C ^ 2 * b + κ * (e ^ 2 - es ^ 2) := by
      rw [hz, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linear_combination κ * hrel
    have hc : κ + (C ^ 2 * inner ℝ Q z / (es * (e + es)) + s / es) = 0 := by
      rw [hQz, hs, hκ]; field_simp; ring
    calc fwd C e es Q z s = z + (C ^ 2 * inner ℝ Q z / (es * (e + es)) + s / es) • Q := rfl
      _ = x + (κ + (C ^ 2 * inner ℝ Q z / (es * (e + es)) + s / es)) • Q := by
          rw [hz]; module
      _ = x := by rw [hc, zero_smul, add_zero]

/-! ## Two parts whose momentum is zero -/

/-- **Two parts whose momentum is zero** (card R281, part (b) pseudo code 1 and 3; DERIVE-SPAN 4.4; a
step of part (a), its step 4). In two or more distance coordinates: for every two rest amounts
`m1, m2 > 0`, every two linear maps `g1, g2` and every state `(x1, x2)` with `x1 + x2 = 0` and
different velocities, if `g1 y1/ε1(y1) + g2 y2/ε2(y2)` takes one value on every outcome `(y1, y2)` of
the pair (momentum and own energy kept) within `δ > 0` of `(x1, x2)`, then
`ε2(x2)·g1 = ε1(x1)·g2`. Hypotheses: mathematics on the definitions `eps` (SA-5) and on the
pair's conserved set. -/
theorem pair_zero (hd : 2 ≤ finrank ℝ E) {C m1 m2 : ℝ} (hC : 0 < C) (hm1 : 0 < m1)
    (hm2 : 0 < m2) (g1 g2 : E →ₗ[ℝ] ℝ) (x1 x2 : E) (hQ : x1 + x2 = 0)
    (hv : (C ^ 2 / eps C m1 x1) • x1 ≠ (C ^ 2 / eps C m2 x2) • x2)
    {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ y1 y2 : E, y1 + y2 = x1 + x2 →
      eps C m1 y1 + eps C m2 y2 = eps C m1 x1 + eps C m2 x2 →
      ‖y1 - x1‖ < δ → ‖y2 - x2‖ < δ →
      g1 y1 / eps C m1 y1 + g2 y2 / eps C m2 y2 = g1 x1 / eps C m1 x1 + g2 x2 / eps C m2 x2) :
    eps C m2 x2 • g1 = eps C m1 x1 • g2 := by
  have hx2 : x2 = -x1 := eq_neg_of_add_eq_zero_right hQ
  subst hx2
  have hx1 : x1 ≠ 0 := by
    intro h; apply hv; rw [h, neg_zero, smul_zero, smul_zero]
  set e1 := eps C m1 x1 with he1
  set e2 := eps C m2 (-x1) with he2
  have he1p : 0 < e1 := eps_pos hC hm1 x1
  have he2p : 0 < e2 := eps_pos hC hm2 (-x1)
  set h : E →ₗ[ℝ] ℝ := e2 • g1 - e1 • g2 with hh
  have hker : ∀ z, ‖z‖ = ‖x1‖ → ‖z - x1‖ < δ → h (z - x1) = 0 := by
    intro z hz hzd
    have hc := hconst z (-z) (by simp) (by
        rw [eps_congr_norm C m1 hz, eps_congr_norm C m2 (p := -z) (p' := -x1)
          (by rw [norm_neg, norm_neg, hz])])
      hzd (by rw [show -z - -x1 = -(z - x1) by abel, norm_neg]; exact hzd)
    rw [eps_congr_norm C m1 hz, eps_congr_norm C m2 (p := -z) (p' := -x1)
      (by rw [norm_neg, norm_neg, hz])] at hc
    rw [← he1, ← he2] at hc
    simp only [hh, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_neg]
      at hc ⊢
    field_simp at hc
    linear_combination hc
  have hspan : Submodule.span ℝ ((fun z => z - x1) '' {z | ‖z‖ = ‖x1‖ ∧ ‖z - x1‖ < δ}) ≤
      LinearMap.ker h := by
    rw [Submodule.span_le]
    rintro _ ⟨z, ⟨hz, hzd⟩, rfl⟩
    exact hker z hz hzd
  have h0 : h = 0 := by
    ext y
    have := hspan (sphere_patch_span hd hx1 hδ y)
    simpa using this
  have := congrArg (fun φ => φ + e1 • g2) h0
  simpa [hh] using this

/-! ## Two parts in motion (Lemma S2) -/

/-- **Two parts in motion: Lemma S2** (card R281, steps 5 and 6; DERIVE-SPAN 4.3). In two or more
distance coordinates: for every two rest amounts `m1, m2 > 0`, every two linear maps `g1, g2` and
every state `(x1, x2)` with `x1 + x2 ≠ 0` and different velocities, if
`g1 y1/ε1(y1) + g2 y2/ε2(y2)` takes one value on every outcome `(y1, y2)` of the pair (momentum and
own energy kept) within `δ > 0` of `(x1, x2)`, then `g1 = 0` and `g2 = 0`.

How the proof follows the card: the pair's outcomes are `fwd` of `(z, −z)` over the sphere of radius
`q = ‖z0‖`, `z0` the base state's momentum where the pair's momentum is zero (`inv_boost`); the value,
cleared of its denominators, is `R`, which vanishes near `z0` and so on the whole sphere
(`sphere_ext`, the card's step 3 in polynomial form). Step 5: the comparison of `m` and `−m` at
`s = 0` and `s = 3/5` (the points `(0, 1)` and `(3/5, 4/5)` of the circle) gives `g1 m = g2 m = 0`
for every `m` across `Q`. Step 6: along `Q`, the cleared value is a polynomial of degree two in
`τ = ⟨Q, z⟩` that vanishes on `[−q‖Q‖, q‖Q‖]`, so everywhere; at its two poles,
`τ = −e·s1/C²` and `τ = e·s2/C²`, it gives `g1 Q = 0` and `g2 Q = 0`. -/
theorem pair_moving (hd : 2 ≤ finrank ℝ E) {C m1 m2 : ℝ} (hC : 0 < C) (hm1 : 0 < m1)
    (hm2 : 0 < m2) (g1 g2 : E →ₗ[ℝ] ℝ) (x1 x2 : E) (hQ : x1 + x2 ≠ 0)
    (hv : (C ^ 2 / eps C m1 x1) • x1 ≠ (C ^ 2 / eps C m2 x2) • x2)
    {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ y1 y2 : E, y1 + y2 = x1 + x2 →
      eps C m1 y1 + eps C m2 y2 = eps C m1 x1 + eps C m2 x2 →
      ‖y1 - x1‖ < δ → ‖y2 - x2‖ < δ →
      g1 y1 / eps C m1 y1 + g2 y2 / eps C m2 y2 = g1 x1 / eps C m1 x1 + g2 x2 / eps C m2 x2) :
    g1 = 0 ∧ g2 = 0 := by
  -- the pair's momentum `Q` and own energy `e`; `es`, its own energy where its momentum is zero
  obtain ⟨Q, hQdef⟩ : ∃ Q : E, Q = x1 + x2 := ⟨_, rfl⟩
  obtain ⟨e1, he1def⟩ : ∃ e1 : ℝ, e1 = eps C m1 x1 := ⟨_, rfl⟩
  obtain ⟨e2, he2def⟩ : ∃ e2 : ℝ, e2 = eps C m2 x2 := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = e1 + e2 := ⟨_, rfl⟩
  rw [← hQdef] at hQ hconst
  rw [← he1def, ← he2def] at hconst hv
  rw [← hedef] at hconst
  have he1 : 0 < e1 := he1def ▸ eps_pos hC hm1 x1
  have he2 : 0 < e2 := he2def ▸ eps_pos hC hm2 x2
  have he : 0 < e := hedef ▸ add_pos he1 he2
  have hNQ : 0 < ‖Q‖ := norm_pos_iff.2 hQ
  have hCQ : C * ‖Q‖ < e := by
    have h1 := norm_add_le x1 x2
    have h2 := mul_norm_lt_eps hC hm1 x1
    have h3 := mul_norm_lt_eps hC hm2 x2
    rw [← he1def] at h2
    rw [← he2def] at h3
    have : C * ‖Q‖ ≤ C * ‖x1‖ + C * ‖x2‖ := by
      rw [← mul_add, hQdef]; exact mul_le_mul_of_nonneg_left h1 hC.le
    rw [hedef]; linarith
  have hrad : 0 < e ^ 2 - C ^ 2 * ‖Q‖ ^ 2 := by
    have : 0 ≤ C * ‖Q‖ := by positivity
    nlinarith
  obtain ⟨es, hesdef⟩ : ∃ es : ℝ, es = Real.sqrt (e ^ 2 - C ^ 2 * ‖Q‖ ^ 2) := ⟨_, rfl⟩
  have hes : 0 < es := hesdef ▸ Real.sqrt_pos.2 hrad
  have hrel : es ^ 2 = e ^ 2 - C ^ 2 * ‖Q‖ ^ 2 := by rw [hesdef]; exact Real.sq_sqrt hrad.le
  have hes0 : es ≠ 0 := hes.ne'
  have hee : e + es ≠ 0 := (add_pos he hes).ne'
  have hC0 : C ≠ 0 := hC.ne'
  have hees : 0 < e ^ 2 - es ^ 2 := by
    have h : e ^ 2 - es ^ 2 = C ^ 2 * ‖Q‖ ^ 2 := by linear_combination -hrel
    rw [h]; positivity
  have hees0 : e ^ 2 - es ^ 2 ≠ 0 := hees.ne'
  -- the two parts where the pair's momentum is zero (the inverse change of readings)
  obtain ⟨z0, hz0⟩ : ∃ z0 : E,
      z0 = x1 + (C ^ 2 * inner ℝ Q x1 / (es * (e + es)) - e1 / es) • Q := ⟨_, rfl⟩
  obtain ⟨z0', hz0'⟩ : ∃ z0' : E,
      z0' = x2 + (C ^ 2 * inner ℝ Q x2 / (es * (e + es)) - e2 / es) • Q := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℝ, s1 = (e * e1 - C ^ 2 * inner ℝ Q x1) / es := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = (e * e2 - C ^ 2 * inner ℝ Q x2) / es := ⟨_, rfl⟩
  obtain ⟨hs1p, hs1sq, hf1⟩ := inv_boost hC hm1 he hes hrel x1 (z := z0)
    (by rw [hz0, he1def]) (s := s1) (by rw [hs1, he1def])
  obtain ⟨hs2p, hs2sq, hf2⟩ := inv_boost hC hm2 he hes hrel x2 (z := z0')
    (by rw [hz0', he2def]) (s := s2) (by rw [hs2, he2def])
  have hinQ : inner ℝ Q x1 + inner ℝ Q x2 = ‖Q‖ ^ 2 := by
    rw [← inner_add_right, ← hQdef, real_inner_self_eq_norm_sq]
  have hsum : s1 + s2 = es := by
    have hnum : e * e1 - C ^ 2 * inner ℝ Q x1 + (e * e2 - C ^ 2 * inner ℝ Q x2) = es ^ 2 := by
      linear_combination -hrel - e * hedef - C ^ 2 * hinQ
    calc s1 + s2 = (e * e1 - C ^ 2 * inner ℝ Q x1 + (e * e2 - C ^ 2 * inner ℝ Q x2)) / es := by
          rw [hs1, hs2]; ring
      _ = es := by rw [hnum, pow_two, mul_div_assoc, div_self hes0, mul_one]
  have hzz : z0' = -z0 := by
    have hb : C ^ 2 * inner ℝ Q x1 + C ^ 2 * inner ℝ Q x2 = e ^ 2 - es ^ 2 := by
      linear_combination C ^ 2 * hinQ + hrel
    have hk : 1 + (C ^ 2 * inner ℝ Q x1 / (es * (e + es)) - e1 / es) +
        (C ^ 2 * inner ℝ Q x2 / (es * (e + es)) - e2 / es) = 0 := by
      have h' : 1 + (C ^ 2 * inner ℝ Q x1 / (es * (e + es)) - e1 / es) +
          (C ^ 2 * inner ℝ Q x2 / (es * (e + es)) - e2 / es) =
          1 + (C ^ 2 * inner ℝ Q x1 + C ^ 2 * inner ℝ Q x2) / (es * (e + es)) - (e1 + e2) / es := by
        ring
      rw [h', hb, ← hedef]
      field_simp
      ring
    rw [eq_neg_iff_add_eq_zero, hz0, hz0']
    calc _ = (1 + (C ^ 2 * inner ℝ Q x1 / (es * (e + es)) - e1 / es) +
          (C ^ 2 * inner ℝ Q x2 / (es * (e + es)) - e2 / es)) • Q := by
          rw [hQdef]; module
      _ = 0 := by rw [hk, zero_smul]
  -- the outcomes of the pair in the frame of the calculation
  have hY1eps : ∀ z, ‖z‖ = ‖z0‖ →
      eps C m1 (fwd C e es Q z s1) = (e * s1 + C ^ 2 * inner ℝ Q z) / es := by
    intro z hz
    exact fwd_eps hC hm1 he hes hrel hs1p (by rw [hz]; exact hs1sq)
  have hY2eps : ∀ z, ‖z‖ = ‖z0‖ →
      eps C m2 (fwd C e es Q (-z) s2) = (e * s2 - C ^ 2 * inner ℝ Q z) / es := by
    intro z hz
    have := fwd_eps hC hm2 he hes hrel hs2p (z := -z)
      (by rw [norm_neg, hz, ← norm_neg z0, ← hzz]; exact hs2sq)
    rw [this, inner_neg_right]; ring
  have hz0ne : z0 ≠ 0 := by
    intro h0
    apply hv
    have hx1 : x1 = (s1 / es) • Q := by
      rw [← hf1, h0]; simp only [fwd, inner_zero_right, mul_zero, zero_div, zero_add]
    have hx2 : x2 = (s2 / es) • Q := by
      rw [← hf2, hzz, h0, neg_zero]
      simp only [fwd, inner_zero_right, mul_zero, zero_div, zero_add]
    have he1' : e1 = e * s1 / es := by
      have := hY1eps z0 rfl
      rw [hf1, h0, inner_zero_right, mul_zero, add_zero, ← he1def] at this
      exact this
    have he2' : e2 = e * s2 / es := by
      have := hY2eps z0 rfl
      rw [← hzz, hf2, h0, inner_zero_right, mul_zero, sub_zero, ← he2def] at this
      exact this
    rw [he1', he2', hx1, hx2, smul_smul, smul_smul]
    congr 1
    field_simp
  have hq : 0 < ‖z0‖ := norm_pos_iff.2 hz0ne
  have hYsum : ∀ z, fwd C e es Q z s1 + fwd C e es Q (-z) s2 = Q := by
    intro z
    have : fwd C e es Q z s1 + fwd C e es Q (-z) s2 = ((s1 + s2) / es) • Q := by
      simp only [fwd, inner_neg_right]; module
    rw [this, hsum, div_self hes0, one_smul]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + C ^ 2 * ‖Q‖ ^ 2 / (es * (e + es)) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hYlip : ∀ z, ‖fwd C e es Q z s1 - x1‖ ≤ K * ‖z - z0‖ := by
    intro z
    rw [← hf1]
    have h1 : fwd C e es Q z s1 - fwd C e es Q z0 s1 =
        (z - z0) + (C ^ 2 * inner ℝ Q (z - z0) / (es * (e + es))) • Q := by
      simp only [fwd, inner_sub_right]; module
    have hc : |C ^ 2 * inner ℝ Q (z - z0) / (es * (e + es))| ≤
        C ^ 2 * (‖Q‖ * ‖z - z0‖) / (es * (e + es)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg C),
        abs_of_pos (mul_pos hes (add_pos he hes))]
      gcongr
      exact abs_real_inner_le_norm Q (z - z0)
    rw [h1]
    calc ‖(z - z0) + (C ^ 2 * inner ℝ Q (z - z0) / (es * (e + es))) • Q‖
        ≤ ‖z - z0‖ + ‖(C ^ 2 * inner ℝ Q (z - z0) / (es * (e + es))) • Q‖ := norm_add_le _ _
      _ = ‖z - z0‖ + |C ^ 2 * inner ℝ Q (z - z0) / (es * (e + es))| * ‖Q‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z - z0‖ + C ^ 2 * (‖Q‖ * ‖z - z0‖) / (es * (e + es)) * ‖Q‖ := by gcongr
      _ = K * ‖z - z0‖ := by rw [hK]; ring
  -- the function `R`: the value at the outcomes, cleared of its denominators
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = C ^ 2 / (es * (e + es)) := ⟨_, rfl⟩
  obtain ⟨G1, hG1def⟩ : ∃ G1 : ℝ, G1 = g1 Q := ⟨_, rfl⟩
  obtain ⟨G2, hG2def⟩ : ∃ G2 : ℝ, G2 = g2 Q := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℝ, k0 = g1 x1 / e1 + g2 x2 / e2 := ⟨_, rfl⟩
  rw [← hk0] at hconst
  have hg1Y : ∀ z, g1 (fwd C e es Q z s1) = g1 z + (ρ * inner ℝ Q z + s1 / es) * G1 := by
    intro z; simp only [fwd, map_add, map_smul, smul_eq_mul]; rw [hρ, hG1def]; ring
  have hg2Y : ∀ z, g2 (fwd C e es Q (-z) s2) =
      -g2 z + (-(ρ * inner ℝ Q z) + s2 / es) * G2 := by
    intro z; simp only [fwd, map_add, map_smul, map_neg, smul_eq_mul, inner_neg_right]
    rw [hρ, hG2def]; ring
  obtain ⟨L, hL⟩ : ∃ L : E →ₗ[ℝ] ℝ, L = innerₗ E Q := ⟨_, rfl⟩
  have hLz : ∀ z, L z = inner ℝ Q z := fun z => by rw [hL]; rfl
  obtain ⟨R, hR⟩ : ∃ R : E → ℝ, R = fun z =>
      ((es • g1 + (es * ρ * G1) • L) z + s1 * G1) * (((-C ^ 2) • L) z + e * s2) +
      (((-es) • g2 + (-(es * ρ * G2)) • L) z + s2 * G2) * ((C ^ 2 • L) z + e * s1) +
      (((-(k0 * C ^ 2)) • L) z + (-(k0 * (e * s1)))) * (((-C ^ 2) • L) z + e * s2) := ⟨_, rfl⟩
  have hRval : ∀ z, R z =
      es * (g1 z + (ρ * inner ℝ Q z + s1 / es) * G1) * (e * s2 - C ^ 2 * inner ℝ Q z)
      + es * (-g2 z + (-(ρ * inner ℝ Q z) + s2 / es) * G2) * (e * s1 + C ^ 2 * inner ℝ Q z)
      - k0 * (e * s1 + C ^ 2 * inner ℝ Q z) * (e * s2 - C ^ 2 * inner ℝ Q z) := by
    intro z
    rw [hR]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLz]
    have h1 : es * (s1 / es) = s1 := by field_simp
    have h2 : es * (s2 / es) = s2 := by field_simp
    linear_combination (-(G1 * (e * s2 - C ^ 2 * inner ℝ Q z))) * h1 +
      (-(G2 * (e * s1 + C ^ 2 * inner ℝ Q z))) * h2
  have hRpoly : ∀ zb w : E, IsPolyFn (fun t => (1 + t ^ 2) ^ 2 * R (circ zb w t)) := by
    intro zb w
    obtain ⟨P, hP⟩ := ((isPolyFn_prod_circ (es • g1 + (es * ρ * G1) • L) ((-C ^ 2) • L)
      (s1 * G1) (e * s2) zb w).add (isPolyFn_prod_circ ((-es) • g2 + (-(es * ρ * G2)) • L)
      (C ^ 2 • L) (s2 * G2) (e * s1) zb w)).add (isPolyFn_prod_circ ((-(k0 * C ^ 2)) • L)
      ((-C ^ 2) • L) (-(k0 * (e * s1))) (e * s2) zb w)
    exact ⟨P, fun t => by rw [← hP, hR]; ring⟩
  -- `R` vanishes on the open part of the pair's sphere near `z0` (the outcomes near the base)
  have hloc : ∀ z, ‖z‖ = ‖z0‖ → ‖z - z0‖ < δ / K → R z = 0 := by
    intro z hz hzd
    have hd1 : ‖fwd C e es Q z s1 - x1‖ < δ := by
      calc _ ≤ K * ‖z - z0‖ := hYlip z
        _ < K * (δ / K) := by gcongr
        _ = δ := by rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hK0.ne', mul_one]
    have hd2 : ‖fwd C e es Q (-z) s2 - x2‖ < δ := by
      have h1 := hYsum z
      have : fwd C e es Q (-z) s2 - x2 = -(fwd C e es Q z s1 - x1) := by
        rw [eq_neg_iff_add_eq_zero]
        calc fwd C e es Q (-z) s2 - x2 + (fwd C e es Q z s1 - x1)
            = (fwd C e es Q z s1 + fwd C e es Q (-z) s2) - (x1 + x2) := by abel
          _ = 0 := by rw [h1, ← hQdef, sub_self]
      rw [this, norm_neg]; exact hd1
    have hD1 : 0 < e * s1 + C ^ 2 * inner ℝ Q z := by
      have := eps_pos hC hm1 (fwd C e es Q z s1)
      rw [hY1eps z hz] at this
      exact (div_pos_iff_of_pos_right hes).1 this
    have hD2 : 0 < e * s2 - C ^ 2 * inner ℝ Q z := by
      have := eps_pos hC hm2 (fwd C e es Q (-z) s2)
      rw [hY2eps z hz] at this
      exact (div_pos_iff_of_pos_right hes).1 this
    have heps : eps C m1 (fwd C e es Q z s1) + eps C m2 (fwd C e es Q (-z) s2) = e := by
      rw [hY1eps z hz, hY2eps z hz, ← add_div]
      have : e * s1 + C ^ 2 * inner ℝ Q z + (e * s2 - C ^ 2 * inner ℝ Q z) = e * es := by
        rw [← hsum]; ring
      rw [this, mul_div_assoc, div_self hes0, mul_one]
    have hc := hconst _ _ (hYsum z) heps hd1 hd2
    rw [hY1eps z hz, hY2eps z hz, hg1Y, hg2Y, div_div_eq_mul_div, div_div_eq_mul_div,
      div_add_div _ _ hD1.ne' hD2.ne', div_eq_iff (mul_ne_zero hD1.ne' hD2.ne')] at hc
    rw [hRval]
    linear_combination hc
  -- so `R` vanishes on the whole sphere (the identity along circles, twice)
  have hRall := sphere_ext hd hRpoly hz0ne (div_pos hδ hK0) hloc
  -- the part across the motion
  obtain ⟨Qh, hQh⟩ : ∃ Qh : E, Qh = (1 / ‖Q‖) • Q := ⟨_, rfl⟩
  have hQQh : inner ℝ Q Qh = ‖Q‖ := by
    rw [hQh, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have hQhn : ‖Qh‖ = 1 := by
    rw [hQh, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have htr : ∀ m : E, inner ℝ Q m = 0 → ‖m‖ = 1 → g1 m = 0 ∧ g2 m = 0 := by
    intro m hQm hm1n
    have hQhm : inner ℝ Qh m = 0 := by rw [hQh, real_inner_smul_left, hQm, mul_zero]
    have key : ∀ σ r : ℝ, σ ^ 2 + r ^ 2 = 1 → r ≠ 0 →
        g1 m * (e * s2 - C ^ 2 * (‖z0‖ * σ * ‖Q‖)) =
          g2 m * (e * s1 + C ^ 2 * (‖z0‖ * σ * ‖Q‖)) := by
      intro σ r hσr hr
      have hn : ∀ r' : ℝ, r' ^ 2 = r ^ 2 →
          ‖(‖z0‖ * σ) • Qh + (‖z0‖ * r') • m‖ = ‖z0‖ := by
        intro r' hr'
        apply norm_eq_of_sq_eq' (norm_nonneg _)
        rw [norm_sq_orth _ _ hQhm, hQhn, hm1n]
        linear_combination ‖z0‖ ^ 2 * hσr + ‖z0‖ ^ 2 * hr'
      have hin : ∀ r' : ℝ,
          inner ℝ Q ((‖z0‖ * σ) • Qh + (‖z0‖ * r') • m) = ‖z0‖ * σ * ‖Q‖ := by
        intro r'
        rw [inner_add_right, real_inner_smul_right, hQQh, real_inner_smul_right, hQm]; ring
      have h1 := hRall _ (hn r rfl)
      have h2 := hRall _ (hn (-r) (by ring))
      rw [hRval, hin] at h1 h2
      simp only [map_add, map_smul, smul_eq_mul] at h1 h2
      have h3 : es * (2 * ‖z0‖ * r) * (g1 m * (e * s2 - C ^ 2 * (‖z0‖ * σ * ‖Q‖)) -
          g2 m * (e * s1 + C ^ 2 * (‖z0‖ * σ * ‖Q‖))) = 0 := by
        linear_combination h1 - h2
      have h4 : es * (2 * ‖z0‖ * r) ≠ 0 :=
        mul_ne_zero hes0 (mul_ne_zero (mul_ne_zero two_ne_zero hq.ne') hr)
      have := (mul_eq_zero.1 h3).resolve_left h4
      linear_combination this
    have k0' := key 0 1 (by norm_num) one_ne_zero
    have k1' := key (3 / 5) (4 / 5) (by norm_num) (by norm_num)
    have hc : 0 < C ^ 2 * (‖z0‖ * (3 / 5) * ‖Q‖) := by positivity
    have hAB : (g1 m + g2 m) * (C ^ 2 * (‖z0‖ * (3 / 5) * ‖Q‖)) = 0 := by
      linear_combination k0' - k1'
    have hAB0 : g1 m + g2 m = 0 := (mul_eq_zero.1 hAB).resolve_right hc.ne'
    have hA : g1 m * (e * (s1 + s2)) = 0 := by linear_combination k0' + e * s1 * hAB0
    rw [hsum] at hA
    have hA0 : g1 m = 0 := (mul_eq_zero.1 hA).resolve_right (mul_pos he hes).ne'
    exact ⟨hA0, by linear_combination hAB0 - hA0⟩
  have hperp : ∀ x, inner ℝ Q x = 0 → g1 x = 0 ∧ g2 x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨h1, h2⟩ := htr ((1 / ‖x‖) • x) (by rw [real_inner_smul_right, hx, mul_zero])
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp)
    rw [map_smul, smul_eq_mul] at h1 h2
    exact ⟨(mul_eq_zero.1 h1).resolve_left (by positivity),
      (mul_eq_zero.1 h2).resolve_left (by positivity)⟩
  have hform : ∀ x, g1 x = inner ℝ Q x / ‖Q‖ ^ 2 * G1 ∧ g2 x = inner ℝ Q x / ‖Q‖ ^ 2 * G2 := by
    intro x
    have hx' : inner ℝ Q (x - (inner ℝ Q x / ‖Q‖ ^ 2) • Q) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp; ring
    obtain ⟨h1, h2⟩ := hperp _ hx'
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, ← hG1def] at h1
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, ← hG2def] at h2
    exact ⟨h1, h2⟩
  -- the part along the motion
  obtain ⟨m0, hQm0, hm0⟩ := exists_across_norm hd Q zero_le_one
  have hQhm0 : inner ℝ Qh m0 = 0 := by rw [hQh, real_inner_smul_left, hQm0, mul_zero]
  have hqN : 0 < ‖z0‖ * ‖Q‖ := mul_pos hq hNQ
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun τ =>
      es * (τ / ‖Q‖ ^ 2 * G1 + (ρ * τ + s1 / es) * G1) * (e * s2 - C ^ 2 * τ)
      + es * (-(τ / ‖Q‖ ^ 2 * G2) + (-(ρ * τ) + s2 / es) * G2) * (e * s1 + C ^ 2 * τ)
      - k0 * (e * s1 + C ^ 2 * τ) * (e * s2 - C ^ 2 * τ) := ⟨_, rfl⟩
  have hfpoly : IsPolyFn f := by
    refine ⟨Polynomial.C es * (Polynomial.X * Polynomial.C (G1 / ‖Q‖ ^ 2) +
        (Polynomial.C ρ * Polynomial.X + Polynomial.C (s1 / es)) * Polynomial.C G1) *
        (Polynomial.C (e * s2) - Polynomial.C (C ^ 2) * Polynomial.X) +
      Polynomial.C es * (-(Polynomial.X * Polynomial.C (G2 / ‖Q‖ ^ 2)) +
        (-(Polynomial.C ρ * Polynomial.X) + Polynomial.C (s2 / es)) * Polynomial.C G2) *
        (Polynomial.C (e * s1) + Polynomial.C (C ^ 2) * Polynomial.X) -
      Polynomial.C k0 * (Polynomial.C (e * s1) + Polynomial.C (C ^ 2) * Polynomial.X) *
        (Polynomial.C (e * s2) - Polynomial.C (C ^ 2) * Polynomial.X), fun τ => ?_⟩
    rw [hf]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hfzero : ∀ τ ∈ Set.Icc (-(‖z0‖ * ‖Q‖)) (‖z0‖ * ‖Q‖), f τ = 0 := by
    intro τ hτ
    have hτa : |τ| ≤ ‖z0‖ * ‖Q‖ := abs_le.2 ⟨hτ.1, hτ.2⟩
    have hτ2 : (τ / ‖Q‖) ^ 2 ≤ ‖z0‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have := sq_le_sq' (abs_le.1 hτa).1 (abs_le.1 hτa).2
      nlinarith
    have hr2 : Real.sqrt (‖z0‖ ^ 2 - (τ / ‖Q‖) ^ 2) ^ 2 = ‖z0‖ ^ 2 - (τ / ‖Q‖) ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hzn : ‖(τ / ‖Q‖) • Qh + Real.sqrt (‖z0‖ ^ 2 - (τ / ‖Q‖) ^ 2) • m0‖ = ‖z0‖ := by
      apply norm_eq_of_sq_eq' (norm_nonneg _)
      rw [norm_sq_orth _ _ hQhm0, hQhn, hm0]
      linear_combination hr2
    have hin : inner ℝ Q ((τ / ‖Q‖) • Qh + Real.sqrt (‖z0‖ ^ 2 - (τ / ‖Q‖) ^ 2) • m0) = τ := by
      rw [inner_add_right, real_inner_smul_right, hQQh, real_inner_smul_right, hQm0, mul_zero,
        add_zero]
      field_simp
    have h := hRall _ hzn
    rw [hRval, (hform _).1, (hform _).2, hin] at h
    rw [hf]
    linear_combination h
  have hall := hfpoly.eq_zero_of_infinite (Set.Icc_infinite (by linarith)) hfzero
  have hN2 : ‖Q‖ ^ 2 = (e ^ 2 - es ^ 2) / C ^ 2 := by
    rw [eq_div_iff (by positivity)]; linear_combination hrel
  have hG1 : G1 = 0 := by
    have hτD : e * s1 + C ^ 2 * (-(e * s1) / C ^ 2) = 0 := by field_simp; ring
    have h := hall (-(e * s1) / C ^ 2)
    have e3 : f (-(e * s1) / C ^ 2) =
        es * G1 * ((-(e * s1) / C ^ 2) / ‖Q‖ ^ 2 + ρ * (-(e * s1) / C ^ 2) + s1 / es) *
          (e * s2 - C ^ 2 * (-(e * s1) / C ^ 2)) +
        (e * s1 + C ^ 2 * (-(e * s1) / C ^ 2)) *
          (es * (-((-(e * s1) / C ^ 2) / ‖Q‖ ^ 2 * G2) +
            (-(ρ * (-(e * s1) / C ^ 2)) + s2 / es) * G2) -
            k0 * (e * s2 - C ^ 2 * (-(e * s1) / C ^ 2))) := by
      rw [hf]; ring
    rw [e3, hτD, zero_mul, add_zero] at h
    have hD2 : e * s2 - C ^ 2 * (-(e * s1) / C ^ 2) = e * es := by
      rw [← hsum]; field_simp; ring
    have hbr : (-(e * s1) / C ^ 2) / ‖Q‖ ^ 2 + ρ * (-(e * s1) / C ^ 2) + s1 / es =
        -(s1 * es) / (e ^ 2 - es ^ 2) := by
      rw [hN2, hρ]; field_simp; ring
    rw [hD2, hbr] at h
    have hne : es * (-(s1 * es) / (e ^ 2 - es ^ 2)) * (e * es) ≠ 0 := by
      have h0 : s1 * es / (e ^ 2 - es ^ 2) ≠ 0 := (div_pos (mul_pos hs1p hes) hees).ne'
      rw [neg_div]
      exact mul_ne_zero (mul_ne_zero hes0 (neg_ne_zero.2 h0)) (mul_ne_zero he.ne' hes0)
    have h'' : es * (-(s1 * es) / (e ^ 2 - es ^ 2)) * (e * es) * G1 = 0 := by
      linear_combination h
    exact (mul_eq_zero.1 h'').resolve_left hne
  have hG2 : G2 = 0 := by
    have hτD : e * s2 - C ^ 2 * (e * s2 / C ^ 2) = 0 := by field_simp; ring
    have h := hall (e * s2 / C ^ 2)
    have e3 : f (e * s2 / C ^ 2) =
        (e * s2 - C ^ 2 * (e * s2 / C ^ 2)) *
          (es * ((e * s2 / C ^ 2) / ‖Q‖ ^ 2 * G1 + (ρ * (e * s2 / C ^ 2) + s1 / es) * G1) -
            k0 * (e * s1 + C ^ 2 * (e * s2 / C ^ 2))) +
        es * G2 * (-((e * s2 / C ^ 2) / ‖Q‖ ^ 2) - ρ * (e * s2 / C ^ 2) + s2 / es) *
          (e * s1 + C ^ 2 * (e * s2 / C ^ 2)) := by
      rw [hf]; ring
    rw [e3, hτD, zero_mul, zero_add] at h
    have hD1 : e * s1 + C ^ 2 * (e * s2 / C ^ 2) = e * es := by
      rw [← hsum]; field_simp
    have hbr : -((e * s2 / C ^ 2) / ‖Q‖ ^ 2) - ρ * (e * s2 / C ^ 2) + s2 / es =
        -(s2 * es) / (e ^ 2 - es ^ 2) := by
      rw [hN2, hρ]; field_simp; ring
    rw [hD1, hbr] at h
    have hne : es * (-(s2 * es) / (e ^ 2 - es ^ 2)) * (e * es) ≠ 0 := by
      have h0 : s2 * es / (e ^ 2 - es ^ 2) ≠ 0 := (div_pos (mul_pos hs2p hes) hees).ne'
      rw [neg_div]
      exact mul_ne_zero (mul_ne_zero hes0 (neg_ne_zero.2 h0)) (mul_ne_zero he.ne' hes0)
    have h'' : es * (-(s2 * es) / (e ^ 2 - es ^ 2)) * (e * es) * G2 = 0 := by
      linear_combination h
    exact (mul_eq_zero.1 h'').resolve_left hne
  constructor
  · ext x; rw [(hform x).1, hG1]; simp
  · ext x; rw [(hform x).2, hG2]; simp

/-! ## Changes of two parts inside the conserved set of all the parts -/

/-- A step of card R281, step 4 (mathematics): `Σ_c update φ i y c = Σ_c φ c + (y − φ i)`. -/
lemma sum_update_univ {M : Type*} [AddCommGroup M] {n : ℕ} (φ : Fin n → M) (i : Fin n) (y : M) :
    ∑ c, Function.update φ i y c = ∑ c, φ c + (y - φ i) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) φ]
  abel

/-- A step of card R281, step 4 (mathematics): a sum over the parts after two parts `a ≠ b` change. -/
lemma sum_update_two {M : Type*} [AddCommGroup M] {n : ℕ} (h : Fin n → E → M) (p : Fin n → E)
    {a b : Fin n} (hab : a ≠ b) (y1 y2 : E) :
    ∑ c, h c (Function.update (Function.update p a y1) b y2 c) =
      ∑ c, h c (p c) + (h a y1 - h a (p a)) + (h b y2 - h b (p b)) := by
  have e1 : (fun c => h c (Function.update (Function.update p a y1) b y2 c)) =
      Function.update (Function.update (fun c => h c (p c)) a (h a y1)) b (h b y2) := by
    funext c
    by_cases hcb : c = b
    · subst hcb; simp
    · by_cases hca : c = a
      · subst hca; simp [hcb]
      · simp [hca, hcb]
  have e2 : ∑ c, h c (Function.update (Function.update p a y1) b y2 c) =
      ∑ c, Function.update (Function.update (fun c => h c (p c)) a (h a y1)) b (h b y2) c := by
    rw [← e1]
  rw [e2, sum_update_univ, sum_update_univ, Function.update_of_ne (Ne.symm hab)]

/-- A step of card R281, step 4 ("keep the others fixed"): a change of two parts `a ≠ b` that keeps their
momentum and own energy keeps the state in the conserved set `shell`. -/
lemma pair_update_mem {n : ℕ} {C : ℝ} {μ : Fin n → ℝ} {P : E} {Etot : ℝ} {p : Fin n → E}
    (hp : p ∈ shell C μ P Etot) {a b : Fin n} (hab : a ≠ b) {y1 y2 : E}
    (hs : y1 + y2 = p a + p b)
    (he : eps C (μ a) y1 + eps C (μ b) y2 = eps C (μ a) (p a) + eps C (μ b) (p b)) :
    Function.update (Function.update p a y1) b y2 ∈ shell C μ P Etot := by
  constructor
  · have h := sum_update_two (fun _ y => y) p hab y1 y2
    rw [h, hp.1]
    calc P + (y1 - p a) + (y2 - p b) = P + ((y1 + y2) - (p a + p b)) := by abel
      _ = P := by rw [hs, sub_self, add_zero]
  · have h := sum_update_two (fun c y => eps C (μ c) y) p hab y1 y2
    rw [h, hp.2]
    linarith

/-- A step of card R281, step 4 ("F restricted to the pair's conserved set is constant"): if
`F = Σ_c g c (p c)/ε_c(p c)` takes one value on the conserved set within `r > 0` of `p1`, then the
pair `a ≠ b` meets the constancy hypothesis of `pair_zero` and `pair_moving` at `(p1 a, p1 b)`. -/
lemma pair_hconst {n : ℕ} {C : ℝ} {μ : Fin n → ℝ} {P : E} {Etot : ℝ} (g : Fin n → E →ₗ[ℝ] ℝ)
    {p1 : Fin n → E} (hp1 : p1 ∈ shell C μ P Etot) {r : ℝ} (hr : 0 < r)
    (hloc : ∀ p ∈ shell C μ P Etot, dist p p1 < r →
      ∑ c, g c (p c) / eps C (μ c) (p c) = ∑ c, g c (p1 c) / eps C (μ c) (p1 c))
    {a b : Fin n} (hab : a ≠ b) :
    ∀ y1 y2 : E, y1 + y2 = p1 a + p1 b →
      eps C (μ a) y1 + eps C (μ b) y2 = eps C (μ a) (p1 a) + eps C (μ b) (p1 b) →
      ‖y1 - p1 a‖ < r → ‖y2 - p1 b‖ < r →
      g a y1 / eps C (μ a) y1 + g b y2 / eps C (μ b) y2 =
        g a (p1 a) / eps C (μ a) (p1 a) + g b (p1 b) / eps C (μ b) (p1 b) := by
  intro y1 y2 hs he h1 h2
  have hmem := pair_update_mem hp1 hab hs he
  have hd : dist (Function.update (Function.update p1 a y1) b y2) p1 < r := by
    rw [dist_pi_lt_iff hr]
    intro c
    by_cases hcb : c = b
    · subst hcb; simpa [dist_eq_norm] using h2
    · by_cases hca : c = a
      · subst hca; simpa [hcb, dist_eq_norm] using h1
      · simpa [hca, hcb] using hr
  have := hloc _ hmem hd
  rw [sum_update_two (fun c y => g c y / eps C (μ c) y) p1 hab y1 y2] at this
  linarith

/-! ## Not every part moves with one velocity (the energy is above its least value) -/

/-- A step of card R281 (mathematics on SA-5): on the conserved set above its least energy
(`√(C²‖P‖² + (Σμ)²C⁴) < Etot`), not every part moves with one velocity (DERIVE-SPAN 2: the least value
is reached exactly when every part moves with one velocity). -/
lemma exists_vel_ne {n : ℕ} {C : ℝ} (hC : 0 < C) {μ : Fin n → ℝ} (hμ : ∀ a, 0 < μ a) {P : E}
    {Etot : ℝ} (hE : Real.sqrt (C ^ 2 * ‖P‖ ^ 2 + (∑ a, μ a) ^ 2 * C ^ 4) < Etot)
    {p : Fin n → E} (hp : p ∈ shell C μ P Etot) : ∃ a b, vel C μ p a ≠ vel C μ p b := by
  by_contra hall
  push Not at hall
  have hEt : 0 < Etot := lt_of_le_of_lt (Real.sqrt_nonneg _) hE
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h2 : Etot = 0 := by rw [← hp.2]; simp
    linarith
  obtain ⟨v, hv⟩ : ∃ v, v = vel C μ p ⟨0, hn⟩ := ⟨_, rfl⟩
  have hva : ∀ a, vel C μ p a = v := fun a => hv ▸ hall a ⟨0, hn⟩
  have hε0 : ∀ a, 0 < eps C (μ a) (p a) := fun a => eps_pos hC (hμ a) (p a)
  have hpa : ∀ a, p a = (eps C (μ a) (p a) / C ^ 2) • v := by
    intro a
    rw [← hva a]
    simp only [vel, smul_smul]
    have : eps C (μ a) (p a) / C ^ 2 * (C ^ 2 / eps C (μ a) (p a)) = 1 := by
      have := (hε0 a).ne'
      field_simp
    rw [this, one_smul]
  have hnorm : ∀ a, C ^ 2 * ‖p a‖ = eps C (μ a) (p a) * ‖v‖ := by
    intro a
    conv_lhs => rw [hpa a]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hε0 a) (by positivity))]
    field_simp
  have hW : ∀ a, eps C (μ a) (p a) ^ 2 * (C ^ 2 - ‖v‖ ^ 2) = μ a ^ 2 * C ^ 6 := by
    intro a
    have h1 := eps_sq C (μ a) (p a)
    linear_combination C ^ 2 * h1 + (C ^ 2 * ‖p a‖ + eps C (μ a) (p a) * ‖v‖) * hnorm a
  have hWpos : 0 < C ^ 2 - ‖v‖ ^ 2 := by
    have h := hW ⟨0, hn⟩
    have h1 : 0 < μ ⟨0, hn⟩ ^ 2 * C ^ 6 := by have := hμ ⟨0, hn⟩; positivity
    have h2 : 0 < eps C (μ ⟨0, hn⟩) (p ⟨0, hn⟩) ^ 2 := by have := hε0 ⟨0, hn⟩; positivity
    rw [← h] at h1
    exact pos_of_mul_pos_right h1 h2.le
  obtain ⟨sW, hsW⟩ : ∃ sW, sW = Real.sqrt (C ^ 2 - ‖v‖ ^ 2) := ⟨_, rfl⟩
  have hsW0 : 0 < sW := hsW ▸ Real.sqrt_pos.2 hWpos
  have hsW2 : sW ^ 2 = C ^ 2 - ‖v‖ ^ 2 := by rw [hsW]; exact Real.sq_sqrt hWpos.le
  have hroot : ∀ a, eps C (μ a) (p a) * sW = μ a * C ^ 3 := by
    intro a
    have h1 : 0 ≤ eps C (μ a) (p a) * sW := by have := hε0 a; positivity
    have h2 : 0 ≤ μ a * C ^ 3 := by have := hμ a; positivity
    apply (pow_left_inj₀ h1 h2 two_ne_zero).1
    rw [mul_pow, hsW2, hW a]
    ring
  have hM : (∑ a, μ a) * C ^ 3 = Etot * sW := by
    rw [← hp.2, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (hroot a).symm
  have hP : P = (Etot / C ^ 2) • v := by
    rw [← hp.1, ← hp.2, Finset.sum_div, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => hpa a
  have hPn : C ^ 2 * ‖P‖ = Etot * ‖v‖ := by
    rw [hP, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hEt (by positivity))]
    field_simp
  have hsq : C ^ 2 * ‖P‖ ^ 2 + (∑ a, μ a) ^ 2 * C ^ 4 = Etot ^ 2 := by
    have h : C ^ 2 * (C ^ 2 * ‖P‖ ^ 2 + (∑ a, μ a) ^ 2 * C ^ 4 - Etot ^ 2) = 0 := by
      linear_combination (C ^ 2 * ‖P‖ + Etot * ‖v‖) * hPn +
        ((∑ a, μ a) * C ^ 3 + Etot * sW) * hM + Etot ^ 2 * hsW2
    have hC2 : C ^ 2 ≠ 0 := by positivity
    have := (mul_eq_zero.1 h).resolve_left hC2
    linarith
  rw [hsq, Real.sqrt_sq hEt.le] at hE
  exact lt_irrefl _ hE

/-! ## A point of the open part where two parts of different velocities have a momentum -/

/-- A step of card R281, step 4 (mathematics): in two or more distance coordinates, with `3 ≤ n` or
`P ≠ 0`, every point `p0` of the conserved set above its least energy has, within every `r > 0`, a
point `p1` of the conserved set with two parts `a ≠ b` of different velocities and
`p1 a + p1 b ≠ 0`. (If the first pair of different velocities has zero momentum, there is a third
part, since `n = 2` would give `P = 0`; that pair turns on its sphere, and one of three turns gives
the pair of `a` and the third part both conditions.) -/
lemma exists_good_pair (hd : 2 ≤ finrank ℝ E) {n : ℕ} {C : ℝ} (hC : 0 < C) {μ : Fin n → ℝ}
    (hμ : ∀ a, 0 < μ a) {P : E} {Etot : ℝ}
    (hE : Real.sqrt (C ^ 2 * ‖P‖ ^ 2 + (∑ a, μ a) ^ 2 * C ^ 4) < Etot)
    (hcase : 3 ≤ n ∨ P ≠ 0) {p0 : Fin n → E} (hp0 : p0 ∈ shell C μ P Etot) {r : ℝ}
    (hr : 0 < r) :
    ∃ p1 ∈ shell C μ P Etot, dist p1 p0 < r ∧
      ∃ a b, a ≠ b ∧ vel C μ p1 a ≠ vel C μ p1 b ∧ p1 a + p1 b ≠ 0 := by
  obtain ⟨a, b, hab⟩ := exists_vel_ne hC hμ hE hp0
  have hane : a ≠ b := fun h => hab (h ▸ rfl)
  by_cases hQ : p0 a + p0 b ≠ 0
  · exact ⟨p0, hp0, by simpa using hr, a, b, hane, hab, hQ⟩
  push Not at hQ
  have hpb : p0 b = -p0 a := eq_neg_of_add_eq_zero_right hQ
  -- a third part
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    by_contra hno
    push Not at hno
    have huniv : (Finset.univ : Finset (Fin n)) = {a, b} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases hc : c = a
      · exact Or.inl hc
      · exact Or.inr (hno c hc)
    have hP0 : P = 0 := by
      rw [← hp0.1, huniv, Finset.sum_pair hane, hQ]
    have hn2 : n = 2 := by
      have := congrArg Finset.card huniv
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hane] at this
      exact this
    rcases hcase with h | h
    · omega
    · exact h hP0
  -- the pair `a`, `b` turns on its sphere (its momentum is zero)
  have ha0 : p0 a ≠ 0 := by
    intro h0
    apply hab
    simp only [vel]
    rw [hpb, h0, neg_zero, smul_zero, smul_zero]
  obtain ⟨w, hw, hwn⟩ := exists_across_norm hd (p0 a) (norm_nonneg (p0 a))
  have hq : 0 < ‖p0 a‖ := norm_pos_iff.2 ha0
  -- the move along the circle, for a parameter `t`
  have hmove : ∀ t : ℝ, 2 * |t| * ‖p0 a‖ < r →
      Function.update (Function.update p0 a (circ (p0 a) w t)) b (-circ (p0 a) w t) ∈
        shell C μ P Etot ∧
      dist (Function.update (Function.update p0 a (circ (p0 a) w t)) b (-circ (p0 a) w t)) p0
        < r := by
    intro t ht
    have hn := norm_circ hw hwn t
    have hd1 := lt_of_le_of_lt (norm_circ_sub_le hw hwn t) ht
    constructor
    · apply pair_update_mem hp0 hane (by rw [hpb]; abel)
      rw [eps_congr_norm C (μ a) hn,
        eps_congr_norm C (μ b) (p := -circ (p0 a) w t) (p' := p0 b)
          (by rw [norm_neg, hn, hpb, norm_neg])]
    · rw [dist_pi_lt_iff hr]
      intro d
      by_cases hdb : d = b
      · subst hdb
        simp only [Function.update_self, dist_eq_norm]
        rw [hpb, show -circ (p0 a) w t - -p0 a = -(circ (p0 a) w t - p0 a) by abel, norm_neg]
        exact hd1
      · by_cases hda : d = a
        · subst hda; simpa [hdb, dist_eq_norm] using hd1
        · simpa [hda, hdb] using hr
  -- the values of the circle at different parameters in (0, 1) differ
  have hinj : ∀ t t' : ℝ, 0 < t → t < 1 → 0 < t' → t' < 1 →
      circ (p0 a) w t = circ (p0 a) w t' → t = t' := by
    intro t t' ht0 ht1 ht0' ht1' heq
    have hw' : inner ℝ w (p0 a) = 0 := by rw [real_inner_comm]; exact hw
    have h := congrArg (fun z => inner ℝ w z) heq
    simp only [circ, inner_add_right, real_inner_smul_right, hw', real_inner_self_eq_norm_sq, hwn,
      mul_zero, zero_add] at h
    have hq2 : 0 < ‖p0 a‖ ^ 2 := by positivity
    have h1 : 2 * t / (1 + t ^ 2) = 2 * t' / (1 + t' ^ 2) := by
      have := mul_right_cancel₀ hq2.ne' h
      exact this
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have h2 : (t - t') * (1 - t * t') = 0 := by linear_combination h1 / 2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · nlinarith
  -- three parameters; at least one gives a good pair `a`, `c`
  set τ0 := min (1 / 4) (r / (8 * ‖p0 a‖)) with hτ0
  have hτ0 : 0 < τ0 := lt_min (by norm_num) (by positivity)
  have hτ1 : τ0 ≤ 1 / 4 := min_le_left _ _
  have hτ2 : τ0 ≤ r / (8 * ‖p0 a‖) := min_le_right _ _
  have hsmall : ∀ k : ℝ, 0 < k → k ≤ 3 → 2 * |k * τ0| * ‖p0 a‖ < r := by
    intro k hk0 hk3
    rw [abs_of_pos (mul_pos hk0 hτ0)]
    have : τ0 * ‖p0 a‖ ≤ r / 8 := by
      calc τ0 * ‖p0 a‖ ≤ r / (8 * ‖p0 a‖) * ‖p0 a‖ := by gcongr
        _ = r / 8 := by field_simp
    nlinarith
  set X := -p0 c with hX
  set Y := (eps C (μ a) (p0 a) / C ^ 2) • vel C μ p0 c with hY
  have hgood : ∀ k : ℝ, 0 < k → k ≤ 3 → circ (p0 a) w (k * τ0) ≠ X →
      circ (p0 a) w (k * τ0) ≠ Y →
      ∃ p1 ∈ shell C μ P Etot, dist p1 p0 < r ∧
        ∃ a b, a ≠ b ∧ vel C μ p1 a ≠ vel C μ p1 b ∧ p1 a + p1 b ≠ 0 := by
    intro k hk0 hk3 hX' hY'
    obtain ⟨hmem, hdist⟩ := hmove (k * τ0) (hsmall k hk0 hk3)
    refine ⟨_, hmem, hdist, a, c, Ne.symm hca, ?_, ?_⟩
    · simp only [vel, Function.update_of_ne hca, Function.update_of_ne hcb,
        Function.update_of_ne hane, Function.update_self]
      intro hv
      apply hY'
      rw [eps_congr_norm C (μ a) (norm_circ hw hwn (k * τ0))] at hv
      rw [hY]
      change circ (p0 a) w (k * τ0) =
        (eps C (μ a) (p0 a) / C ^ 2) • ((C ^ 2 / eps C (μ c) (p0 c)) • p0 c)
      rw [← hv, smul_smul]
      have hε := eps_pos hC (hμ a) (p0 a)
      rw [show eps C (μ a) (p0 a) / C ^ 2 * (C ^ 2 / eps C (μ a) (p0 a)) = 1 by field_simp,
        one_smul]
    · simp only [Function.update_of_ne hca, Function.update_of_ne hcb,
        Function.update_of_ne hane, Function.update_self]
      intro h0
      apply hX'
      rw [hX]
      exact eq_neg_of_add_eq_zero_left h0
  have ht : ∀ k : ℝ, 0 < k → k ≤ 3 → 0 < k * τ0 ∧ k * τ0 < 1 := by
    intro k hk0 hk3
    exact ⟨mul_pos hk0 hτ0, by nlinarith⟩
  have hz12 : circ (p0 a) w (1 * τ0) ≠ circ (p0 a) w (2 * τ0) := by
    intro h
    have := hinj _ _ (ht 1 one_pos (by norm_num)).1 (ht 1 one_pos (by norm_num)).2
      (ht 2 two_pos (by norm_num)).1 (ht 2 two_pos (by norm_num)).2 h
    linarith
  have hz13 : circ (p0 a) w (1 * τ0) ≠ circ (p0 a) w (3 * τ0) := by
    intro h
    have := hinj _ _ (ht 1 one_pos (by norm_num)).1 (ht 1 one_pos (by norm_num)).2
      (ht 3 (by norm_num) le_rfl).1 (ht 3 (by norm_num) le_rfl).2 h
    linarith
  have hz23 : circ (p0 a) w (2 * τ0) ≠ circ (p0 a) w (3 * τ0) := by
    intro h
    have := hinj _ _ (ht 2 two_pos (by norm_num)).1 (ht 2 two_pos (by norm_num)).2
      (ht 3 (by norm_num) le_rfl).1 (ht 3 (by norm_num) le_rfl).2 h
    linarith
  by_cases g1 : circ (p0 a) w (1 * τ0) ≠ X ∧ circ (p0 a) w (1 * τ0) ≠ Y
  · exact hgood 1 one_pos (by norm_num) g1.1 g1.2
  by_cases g2 : circ (p0 a) w (2 * τ0) ≠ X ∧ circ (p0 a) w (2 * τ0) ≠ Y
  · exact hgood 2 two_pos (by norm_num) g2.1 g2.2
  by_cases g3 : circ (p0 a) w (3 * τ0) ≠ X ∧ circ (p0 a) w (3 * τ0) ≠ Y
  · exact hgood 3 (by norm_num) le_rfl g3.1 g3.2
  exfalso
  rw [not_and_or, not_not, not_not] at g1 g2 g3
  rcases g1 with h1 | h1 <;> rcases g2 with h2 | h2 <;> rcases g3 with h3 | h3
  all_goals first
    | exact hz12 (h1.trans h2.symm)
    | exact hz13 (h1.trans h3.symm)
    | exact hz23 (h2.trans h3.symm)

/-! ## The frozen statements -/

/-- **In two or more distance coordinates, the outcomes of a change span every direction of the parts'
velocities, for every body whose momentum is not zero and for every body of three or more parts at
any momentum** (register row R281, part (a); card `proof_cards\R281_SPAN.md`, part (a); FROZEN.json
row index 435; DERIVE-SPAN, SPAN-G (a)).

For every finite-dimensional real inner-product space `E` with `2 ≤ finrank ℝ E`, every number `n` of
parts, every `C > 0`, every rest amounts `μ a > 0`, every momentum `P`, every `Etot` above the least
value `√(C²‖P‖² + (Σμ)²C⁴)`, every outcome set `Out` inside the conserved set `shell C μ P Etot` that
holds an open part of it (COL-OPEN: an open `U` meets the conserved set, and `U ∩ shell ⊆ Out`),
every state before `pb` in the conserved set, and `3 ≤ n` or `P ≠ 0`: every `z : Fin n → E` lies in
the span of the differences `vel C μ p − vel C μ pb`, `p ∈ Out`. With each `z` of the body placed at
its parts `K` of the global index of parts, zero elsewhere (the card's `Pi.single`-extension, not
written in Lean here), this is `at_once_from_energy`'s `hspan` for the body's parts `K`.

Inputs (card R281 (a), labelled): `E`, `2 ≤ finrank ℝ E` (MATH; three distance coordinates the allowed
case; `d = 1` is SPAN-G (c), not this statement); `n`, `C > 0`, `μ a > 0` (MATH); `eps`, `vel`
(SA-5, special relativity at a place, IMPORT reduced to its anchors); `shell` (DERIVED from A3.4
and A3.1 with D7 of Document 5: registry 2.1, H1 with HOLD-E, NL); `hE` (MATH: a change is possible at
all); `hOut`, `hopen` (COL-OPEN: HYPOTHESIS on the options Granularity provides; how the collapse
draws among them is out of scope, registry 2.1); `pb ∈ shell` (DEFINITION); `3 ≤ n ∨ P ≠ 0` (MATH).
The proof does not use `hOut` and `hpb`: the conclusion holds for every outcome set that holds an
open part of the conserved set and for every `pb` (the frozen text carries both; nothing is dropped
from the statement). Anchor: A3.1, A3.4; SA-5; registry 2.1. Class: GENERAL (CHECK-FREEZE-7: "GENERAL
(every E with finrank ≥ 2, every n with 3 ≤ n or P ≠ 0)"). A member of the class (FROZEN.json row
435): `E = ℝ²`, `n = 3`, `C = 1`, every rest amount `3/4`, `P = 0`, momenta `(x, −x, 0)` with
`‖x‖ = 1`, `Etot = 13/4`, `Out = shell`, `U = univ`, `pb` that state (every hypothesis met:
`5/4 + 5/4 + 3/4 = 13/4 > 9/4`). Where this touches established physics (DERIVE-SPAN section 7):
the premise under test, on Document 5's comparison side, is that what acts on a body at a moment is
fixed by what the other bodies were a light-time earlier. This statement is H4, the span on which
Document 5's Corollary A1 and Theorem B2 rest, now for every body of its class on COL-OPEN, not for
checked instances; SA-5 is special relativity's own kinematics at a place (no general relativity
enters the span).

Pseudo code (card `proof_cards\R281_SPAN.md`, part (a), word for word):
  1. include Mathlib and gemini `Proofs/General/Scale.lean` (`exists_across`). `Proofs/General/AtOnce.lean` is not included: neither the statement nor the proof uses it; the conclusion is the span over the body's own parts, and placed at the body's parts K of the global index of parts, zero elsewhere, it is `at_once_from_energy`'s `hspan`.
  2. step: suppose the span S ≠ ⊤; call `Submodule.exists_dual_map_eq_bot_of_lt_top` (Mathlib/LinearAlgebra/Dual/Lemmas.lean:359): a nonzero functional Λ on Fin n → E vanishing on S; write Λ(z) = Σ_a ⟨λ_a, z a⟩. So F(p) = Σ_a ⟨λ_a, vel(μ a, p a)⟩ is constant on Out (and equal to F(p_b)).
  3. step (the identity along circles: DERIVE-SPAN 4.2 in polynomial form, with no analyticity and no connectedness of the shell): take p0 in the open part U ∩ shell and δ > 0 with the ball of radius δ about p0 inside U; F takes one value on the conserved set within δ/2 of every point p1 within δ/2 of p0. At p1, for a pair a ≠ b with the others kept, the pair's outcomes are the change of readings of (z, −z) with z on a sphere of radius ‖z0‖ (step 5); F there, cleared of its denominators, is R(z), and (1 + t²)²·R(circ zb w t) is a polynomial in t along every circle `circ zb w` of the sphere; R vanishes near z0, so along every circle through z0 at infinitely many parameters, so at every point of the sphere (call `Polynomial.eq_zero_of_infinite_isRoot`; `circle_ext`, and `sphere_ext` for −z0).
  4. step (a good pair inside the open part, `exists_good_pair`, in place of DERIVE-SPAN 4.5's dimension argument): with 3 ≤ n or P ≠ 0, within δ/2 of p0 there is p1 in the shell with two parts a ≠ b of different velocities and p1 a + p1 b ≠ 0 (above the least energy not every part moves with one velocity, `exists_vel_ne`; if that pair's momentum is zero, a third part exists, since n = 2 would give P = 0, and one of three turns of the pair on its sphere gives a and the third part both conditions); keep the others fixed; F restricted to the pair's conserved set is constant (`pair_hconst`); step 5 gives λ_a = λ_b = 0; every other part c moves with a velocity different from a's or from b's, and with that part d, step 5 (p1 c + p1 d ≠ 0) or the pair of zero momentum (p1 c + p1 d = 0: ε_d·λ_c = ε_c·λ_d, `pair_zero`, DERIVE-SPAN 4.4) gives λ_c = 0.
  5. step (Lemma S2, two parts of momentum Q ≠ 0, DERIVE-SPAN 4.3, `pair_moving`): out2 is `fwd C e es Q z s` = z + (C²⟨Q, z⟩/(es(e + es)) + s/es)·Q, the change of readings from the reading in which the pair's momentum is zero, written without V̂ (so it holds at Q = 0 too), with e the pair's own energy and es = √(e² − C²‖Q‖²); the base state's parameters z0, s1, s2 come from the inverse change (`inv_boost`); prove it keeps each part's rest amount and lies on the pair's conserved set (`fwd_eps`; algebra with `Real.sqrt`: `Real.sq_sqrt`); take m with ⟨Q, m⟩ = 0, ‖m‖ = 1 (call `exists_across`, Scale.lean:954, through `exists_across_norm`); compare z = ‖z0‖(σQ̂ + r·m) and z = ‖z0‖(σQ̂ − r·m), with σ² + r² = 1 and r ≠ 0: ⟨λ₁, m⟩(e·s2 − C²‖z0‖σ‖Q‖) = ⟨λ₂, m⟩(e·s1 + C²‖z0‖σ‖Q‖); evaluate at σ = 0 and σ = 3/5 (the points (0, 1) and (3/5, 4/5) of the circle): ⟨λ₁, m⟩ = ⟨λ₂, m⟩ = 0 for every m across Q.
  6. step: along Q̂: by step 5, ⟨λ_a, x⟩ = (⟨Q, x⟩/‖Q‖²)·⟨λ_a, Q⟩; the cleared value at the outcome with τ = ⟨Q, z⟩ is a polynomial of degree ≤ 2 in τ vanishing on [−‖z0‖‖Q‖, ‖z0‖‖Q‖]; call `Polynomial.eq_zero_of_infinite_isRoot` (Mathlib/Algebra/Polynomial/Roots.lean:170): it vanishes for every τ; read it at its two poles, τ = −e·s1/C² and τ = e·s2/C² (where one factor of the cleared denominator vanishes): ⟨λ₁, Q⟩ = ⟨λ₂, Q⟩ = 0, so λ₁ = λ₂ = 0 (in place of the linear system in (l₁, l₂, k); DERIVE-SPAN 4.3 step 7's distinct poles).
  7. step: every λ_a = 0, so Λ = 0, a contradiction; S = ⊤.

This proof follows the seven steps. Steps 1 and 3 to 6 were brought to this proof in round 7
(REV-LEAN-7G R7G-07, from LEAN-WRITER-7G's list); before, step 1 also included
`Proofs/General/AtOnce.lean`, step 3 used analyticity on the whole shell, step 4 constructed `p*` by
DERIVE-SPAN 4.5's dimension argument, and steps 5 and 6 compared `u = sV̂ ± √(1 − s²)m̂` and
solved a linear system. In step 2, `Λ`'s parts are the linear maps `g a = Λ ∘ single a`
(`⟨λ_a, ·⟩`), so `Λ(vel p) = C²·Σ_a g a (p a)/ε_a(p a)`.

Gate (CHECK-FREEZE-7, row 50 of its section 5: FREEZE AS PROPOSED; CHECK-HOLD-G section 7: GO,
POSSIBLE): 1 PASS (COL-OPEN a hypothesis); 2 PASS; 3 PASS (force-carrying-excitation 3.3 (i);
gr-doc5-at-once NU-5, P10); 4 PASS (`at_once_from_energy` takes the span as a hypothesis); 5 PASS
(A3.1, A3.4; SA-5; registry 2.1); 6 PASS; 7 POSSIBLE, now proved; 8 PASS (stronger than the row).
G8: N = 1, S = W = T = 0.

Placement (LEAN-WRITER-7G, 7 December 2026): register row R281, `plan\ROUND7_WRITING_PLAN.md`
ROOT-G round 7 # 2 (WRITE); the statement is the text frozen in `plan\FROZEN.json` row index 435,
byte for byte (`tools\freeze_hash.py` `sha256_full` f52a17ece75a9c04...). -/
theorem span_every_direction (hd : 2 ≤ finrank ℝ E) {n : ℕ} (C : ℝ) (hC : 0 < C)
    (μ : Fin n → ℝ) (hμ : ∀ a, 0 < μ a) (P : E) (Etot : ℝ)
    (hE : Real.sqrt (C ^ 2 * ‖P‖ ^ 2 + (∑ a, μ a) ^ 2 * C ^ 4) < Etot)
    (Out : Set (Fin n → E)) (hOut : Out ⊆ shell C μ P Etot)
    (hopen : ∃ U : Set (Fin n → E), IsOpen U ∧ (U ∩ shell C μ P Etot).Nonempty ∧
      U ∩ shell C μ P Etot ⊆ Out)
    (pb : Fin n → E) (hpb : pb ∈ shell C μ P Etot) (hcase : 3 ≤ n ∨ P ≠ 0) :
    ∀ z : Fin n → E, z ∈ Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out) := by
  -- `hOut` and `hpb` are not used (see the docstring); the frozen text carries them
  have _ := hOut
  have _ := hpb
  obtain ⟨U, hUo, ⟨p0, hp0U, hp0S⟩, hUOut⟩ := hopen
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo p0 hp0U
  intro z
  by_contra hz
  have hlt : Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out) < ⊤ :=
    lt_top_iff_ne_top.2 fun h => hz (h ▸ Submodule.mem_top)
  obtain ⟨f, hf0, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  have hfv : ∀ p ∈ Out, f (vel C μ p - vel C μ pb) = 0 := by
    intro p hp
    have h : f (vel C μ p - vel C μ pb) ∈
        (Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨p, hp, rfl⟩)
    rw [hfS] at h
    exact (Submodule.mem_bot ℝ).1 h
  obtain ⟨g, hg⟩ : ∃ g : Fin n → E →ₗ[ℝ] ℝ,
      g = fun a => f.comp (LinearMap.single ℝ (fun _ : Fin n => E) a) := ⟨_, rfl⟩
  have hfsum : ∀ y : Fin n → E, f y = ∑ a, g a (y a) := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum, hg]
    rfl
  have hFvel : ∀ p, f (vel C μ p) = C ^ 2 * ∑ a, g a (p a) / eps C (μ a) (p a) := by
    intro p
    rw [hfsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [vel, map_smul, smul_eq_mul]
    ring
  have hFc : ∀ p ∈ Out, ∑ a, g a (p a) / eps C (μ a) (p a) =
      ∑ a, g a (pb a) / eps C (μ a) (pb a) := by
    intro p hp
    have h := hfv p hp
    rw [map_sub, hFvel, hFvel, sub_eq_zero] at h
    exact mul_left_cancel₀ (by positivity) h
  -- a point of the open part with a good pair
  obtain ⟨p1, hp1, hd1, a, b, hab, hvab, hQab⟩ :=
    exists_good_pair hd hC hμ hE hcase hp0S (half_pos hδ)
  have hloc1 : ∀ p ∈ shell C μ P Etot, dist p p1 < δ / 2 →
      ∑ c, g c (p c) / eps C (μ c) (p c) = ∑ c, g c (p1 c) / eps C (μ c) (p1 c) := by
    intro p hp hd
    have hpU : p ∈ U := hball (by
      calc dist p p0 ≤ dist p p1 + dist p1 p0 := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hd hd1
        _ = δ := by ring)
    have hp1U : p1 ∈ U := hball (by
      change dist p1 p0 < δ
      linarith)
    rw [hFc p (hUOut ⟨hpU, hp⟩), hFc p1 (hUOut ⟨hp1U, hp1⟩)]
  -- the two-part results at `p1`
  have hpair : ∀ a' b', a' ≠ b' → vel C μ p1 a' ≠ vel C μ p1 b' →
      (p1 a' + p1 b' ≠ 0 → g a' = 0 ∧ g b' = 0) ∧
      (p1 a' + p1 b' = 0 → eps C (μ b') (p1 b') • g a' = eps C (μ a') (p1 a') • g b') := by
    intro a' b' hne hv
    have hc := pair_hconst g hp1 (half_pos hδ) hloc1 hne
    exact ⟨fun hQ => pair_moving hd hC (hμ a') (hμ b') (g a') (g b') (p1 a') (p1 b') hQ hv
        (half_pos hδ) hc,
      fun hQ => pair_zero hd hC (hμ a') (hμ b') (g a') (g b') (p1 a') (p1 b') hQ hv
        (half_pos hδ) hc⟩
  obtain ⟨hga, hgb⟩ := (hpair a b hab hvab).1 hQab
  have hkill : ∀ c d, c ≠ d → vel C μ p1 c ≠ vel C μ p1 d → g d = 0 → g c = 0 := by
    intro c d hcd hv hgd
    have hk := hpair c d hcd hv
    by_cases hQ : p1 c + p1 d = 0
    · have h := hk.2 hQ
      rw [hgd, smul_zero] at h
      exact (smul_eq_zero.1 h).resolve_left (eps_pos hC (hμ d) (p1 d)).ne'
    · exact (hk.1 hQ).1
  have hall : ∀ c, g c = 0 := by
    intro c
    by_cases hca : c = a
    · rw [hca]; exact hga
    by_cases hcb : c = b
    · rw [hcb]; exact hgb
    by_cases hvca : vel C μ p1 c = vel C μ p1 a
    · exact hkill c b hcb (fun h => hvab (hvca.symm.trans h)) hgb
    · exact hkill c a hca hvca hga
  apply hf0
  exact LinearMap.ext fun y => by rw [hfsum]; simp [hall]

/-- **Two parts whose momentum is zero have the confined span, exactly** (register row R281, part (b);
card `proof_cards\R281_SPAN.md`, part (b); FROZEN.json row index 436; DERIVE-SPAN, SPAN-G (b)).

For every finite-dimensional real inner-product space `E` with `2 ≤ finrank ℝ E`, every `C > 0`,
every two rest amounts `μ 0, μ 1 > 0`, every `Etot` above the least value `√((Σμ)²C⁴)`, every outcome
set `Out` inside the conserved set `shell C μ 0 Etot` that holds an open part of it (COL-OPEN), and
every state before `pb` in the conserved set: the parts' own energies take one value `e₁`, `e₂` at
every point of the conserved set, and the span of the differences `vel C μ p − vel C μ pb`,
`p ∈ Out`, is exactly `{z | e₁ z₀ + e₂ z₁ = 0}`. The class where part (a)'s full span fails:
`n = 2`, `P = 0` are the mathematics' exception (SPAN-G (b)), not a chosen case.

Inputs (card R281 (b), labelled): as part (a) with `n = 2` and `P = 0` (`Out ⊆ shell` with COL-OPEN
for `d ≥ 2`): `E`, `2 ≤ finrank ℝ E` (MATH); `C > 0`, `μ a > 0` (MATH); `eps`, `vel` (SA-5, IMPORT
reduced to its anchors); `shell` (DERIVED from A3.4 and A3.1 with D7 of Document 5); `hE` (MATH);
`hOut`, `hopen` (COL-OPEN: HYPOTHESIS); `pb ∈ shell` (DEFINITION). Anchor: A3.1, A3.4; SA-5; registry
2.1. Class: GENERAL for its class (CHECK-FREEZE-7: "GENERAL for its class (two parts at zero total
momentum; SPAN-G's exception)"). A member of the class (FROZEN.json row 436): `E = ℝ²`, `C = 1`,
both rest amounts `3/4`, momenta `(x, −x)` with `‖x‖ = 1`, `Etot = 5/2`, `Out = shell`, `U = univ`.
Where this touches established physics: as part (a); here the span is confined, so H4 stays false
for a body of two parts at zero momentum, as Document 5 already says (DERIVE-SPAN 4.7).

Pseudo code (card `proof_cards\R281_SPAN.md`, part (b), word for word):
  1 on the shell with P = 0, p 1 = −p 0 and ‖p 0‖ = q fixed, so ε₁ = e₁, ε₂ = e₂ (algebra); 2 e₁·vel₁ + e₂·vel₂ = C²(p 0 + p 1) = 0, so the span lies in the subspace; 3 the differences (C²q/e₁)(u − u′) for unit u, u′ (with the matching second component) span it (d ≥ 2: the unit sphere spans E).

This proof follows the three steps: 1 is `hsh`, `hnorm`, `hn1` (`q` is fixed because the own energy
rises strictly with the size of the momentum, `eps_lt_of_norm_lt`); 2 is the first direction
(`Submodule.span_le` into the kernel of `z ↦ e₁z₀ + e₂z₁`); 3 is the second direction, with the
differences over the open part of the sphere inside `Out` (COL-OPEN), which span `E` by
`sphere_patch_span` (`d ≥ 2`), mapped by the linear map `Ψ y = ((C²/e₁)y, −(C²/e₂)y)`.

Gate (CHECK-FREEZE-7, row 51 of its section 5: FREEZE AS PROPOSED; CHECK-HOLD-G section 7: GO,
LIKELY): d ≥ 2 as the card has it. G8: N = 1 (general for its class), S = W = T = 0.

Placement (LEAN-WRITER-7G, 7 December 2026): register row R281, `plan\ROUND7_WRITING_PLAN.md`
ROOT-G round 7 # 3 (WRITE); the statement is the text frozen in `plan\FROZEN.json` row index 436,
byte for byte (`tools\freeze_hash.py` `sha256_full` 4d7f2f0846302563...). -/
theorem span_confined_two_parts (hd : 2 ≤ finrank ℝ E) (C : ℝ) (hC : 0 < C)
    (μ : Fin 2 → ℝ) (hμ : ∀ a, 0 < μ a) (Etot : ℝ)
    (hE : Real.sqrt ((∑ a, μ a) ^ 2 * C ^ 4) < Etot)
    (Out : Set (Fin 2 → E)) (hOut : Out ⊆ shell C μ 0 Etot)
    (hopen : ∃ U : Set (Fin 2 → E), IsOpen U ∧ (U ∩ shell C μ 0 Etot).Nonempty ∧
      U ∩ shell C μ 0 Etot ⊆ Out)
    (pb : Fin 2 → E) (hpb : pb ∈ shell C μ 0 Etot) :
    ∃ e₁ e₂ : ℝ, (∀ p ∈ shell C μ (0 : E) Etot, eps C (μ 0) (p 0) = e₁ ∧ eps C (μ 1) (p 1) = e₂) ∧
      (Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out) : Set (Fin 2 → E)) =
        {z | e₁ • z 0 + e₂ • z 1 = 0} := by
  -- every point of the conserved set: `p 1 = -p 0`, and the energies add to `Etot`
  have hsh : ∀ p ∈ shell C μ (0 : E) Etot,
      p 1 = -p 0 ∧ eps C (μ 0) (p 0) + eps C (μ 1) (p 1) = Etot := by
    intro p hp
    have h1 := hp.1
    have h2 := hp.2
    rw [Fin.sum_univ_two] at h1 h2
    exact ⟨eq_neg_of_add_eq_zero_right h1, h2⟩
  obtain ⟨hpb1, hpbE⟩ := hsh pb hpb
  -- the size of the momenta is one value on the conserved set
  have hnorm : ∀ p ∈ shell C μ (0 : E) Etot, ‖p 0‖ = ‖pb 0‖ := by
    intro p hp
    obtain ⟨hp1, hpE⟩ := hsh p hp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := eps_lt_of_norm_lt hC (μ := μ 0) hlt
      have h1 := eps_lt_of_norm_lt hC (μ := μ 1) (p := p 1) (p' := pb 1)
        (by rw [hp1, hpb1, norm_neg, norm_neg]; exact hlt)
      linarith
    · have h0 := eps_lt_of_norm_lt hC (μ := μ 0) hgt
      have h1 := eps_lt_of_norm_lt hC (μ := μ 1) (p := pb 1) (p' := p 1)
        (by rw [hp1, hpb1, norm_neg, norm_neg]; exact hgt)
      linarith
  have hn1 : ∀ p ∈ shell C μ (0 : E) Etot, ‖p 1‖ = ‖pb 1‖ := by
    intro p hp
    rw [(hsh p hp).1, hpb1, norm_neg, norm_neg, hnorm p hp]
  refine ⟨eps C (μ 0) (pb 0), eps C (μ 1) (pb 1),
    fun p hp => ⟨eps_congr_norm _ _ (hnorm p hp), eps_congr_norm _ _ (hn1 p hp)⟩, ?_⟩
  obtain ⟨e1, he1def⟩ : ∃ e1, e1 = eps C (μ 0) (pb 0) := ⟨_, rfl⟩
  obtain ⟨e2, he2def⟩ : ∃ e2, e2 = eps C (μ 1) (pb 1) := ⟨_, rfl⟩
  rw [← he1def, ← he2def]
  have he1 : 0 < e1 := he1def ▸ eps_pos hC (hμ 0) _
  have he2 : 0 < e2 := he2def ▸ eps_pos hC (hμ 1) _
  have hv0 : ∀ p ∈ shell C μ (0 : E) Etot, vel C μ p 0 = (C ^ 2 / e1) • p 0 := by
    intro p hp
    simp only [vel]
    rw [eps_congr_norm _ _ (hnorm p hp), ← he1def]
  have hv1 : ∀ p ∈ shell C μ (0 : E) Etot, vel C μ p 1 = -((C ^ 2 / e2) • p 0) := by
    intro p hp
    simp only [vel]
    rw [eps_congr_norm _ _ (hn1 p hp), ← he2def, (hsh p hp).1, smul_neg]
  have hc1 : e1 * (C ^ 2 / e1) = C ^ 2 := by field_simp
  have hc2 : e2 * (C ^ 2 / e2) = C ^ 2 := by field_simp
  ext z
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · -- the span lies in the subspace `e₁ z₀ + e₂ z₁ = 0`
    intro hz
    have hle : Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out) ≤
        LinearMap.ker (e1 • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E) 0 +
          e2 • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E) 1) := by
      rw [Submodule.span_le]
      rintro _ ⟨p, hp, rfl⟩
      have hpS := hOut hp
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.sub_apply]
      rw [hv0 p hpS, hv0 pb hpb, hv1 p hpS, hv1 pb hpb]
      simp only [smul_sub, smul_neg, smul_smul, hc1, hc2]
      abel
    have := hle hz
    simpa using this
  · -- the subspace lies in the span (the open part of the sphere spans every direction)
    intro hz
    obtain ⟨U, hUo, ⟨ps, hpsU, hpsS⟩, hUOut⟩ := hopen
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo ps hpsU
    obtain ⟨hps1, hpsE⟩ := hsh ps hpsS
    have hps0 : ps 0 ≠ 0 := by
      intro h0
      have e0 : eps C (μ 0) (ps 0) = μ 0 * C ^ 2 := by
        apply eps_eq_of_sq (by have := hμ 0; positivity); rw [h0, norm_zero]; ring
      have e1' : eps C (μ 1) (ps 1) = μ 1 * C ^ 2 := by
        apply eps_eq_of_sq (by have := hμ 1; positivity); rw [hps1, h0, neg_zero, norm_zero]; ring
      have hs : Real.sqrt ((∑ a, μ a) ^ 2 * C ^ 4) = (μ 0 + μ 1) * C ^ 2 := by
        rw [Fin.sum_univ_two, show (μ 0 + μ 1) ^ 2 * C ^ 4 = ((μ 0 + μ 1) * C ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by have := hμ 0; have := hμ 1; positivity)]
      rw [hs] at hE
      linarith
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : E →ₗ[ℝ] (Fin 2 → E), Ψ = LinearMap.pi
        ![(C ^ 2 / e1) • LinearMap.id, (-(C ^ 2 / e2)) • LinearMap.id] := ⟨_, rfl⟩
    have hΨ0 : ∀ y, Ψ y 0 = (C ^ 2 / e1) • y := fun y => by rw [hΨ]; simp
    have hΨ1 : ∀ y, Ψ y 1 = (-(C ^ 2 / e2)) • y := fun y => by rw [hΨ]; simp
    have hD : ((fun y => y - ps 0) '' {y | ‖y‖ = ‖ps 0‖ ∧ ‖y - ps 0‖ < δ}) ⊆
        (Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out)).comap Ψ := by
      rintro _ ⟨y, ⟨hy, hyd⟩, rfl⟩
      obtain ⟨py, hpy⟩ : ∃ py : Fin 2 → E, py = ![y, -y] := ⟨_, rfl⟩
      have hpy0 : py 0 = y := by rw [hpy]; rfl
      have hpy1 : py 1 = -y := by rw [hpy]; rfl
      have hpyS : py ∈ shell C μ (0 : E) Etot := by
        constructor
        · rw [Fin.sum_univ_two, hpy0, hpy1, add_neg_cancel]
        · rw [Fin.sum_univ_two, hpy0, hpy1, ← hpsE, eps_congr_norm _ _ hy,
            eps_congr_norm C (μ 1) (p := -y) (p' := ps 1) (by rw [norm_neg, hy, hps1, norm_neg])]
      have hpyd : dist py ps < δ := by
        rw [dist_pi_lt_iff hδ]
        intro i
        fin_cases i
        · simpa [hpy0, dist_eq_norm] using hyd
        · simp only [Fin.mk_one, dist_eq_norm, hpy1, hps1]
          rw [show -y - -ps 0 = -(y - ps 0) by abel, norm_neg]
          exact hyd
      have hpyO : py ∈ Out := hUOut ⟨hball hpyd, hpyS⟩
      have hpsO : ps ∈ Out := hUOut ⟨hpsU, hpsS⟩
      have hmem := Submodule.sub_mem _
        (Submodule.subset_span ⟨py, hpyO, rfl⟩ :
          vel C μ py - vel C μ pb ∈ Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out))
        (Submodule.subset_span ⟨ps, hpsO, rfl⟩ :
          vel C μ ps - vel C μ pb ∈ Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out))
      have heq : Ψ (y - ps 0) = vel C μ py - vel C μ pb - (vel C μ ps - vel C μ pb) := by
        funext i
        fin_cases i
        · simp only [Fin.zero_eta, Pi.sub_apply, hΨ0, hv0 py hpyS, hv0 ps hpsS, hpy0, smul_sub]
          abel
        · simp only [Fin.mk_one, Pi.sub_apply, hΨ1, hv1 py hpyS, hv1 ps hpsS, hpy0, smul_sub,
            neg_smul]
          abel
      change Ψ (y - ps 0) ∈ Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out)
      rw [heq]
      exact hmem
    have hall : ∀ y, Ψ y ∈ Submodule.span ℝ ((fun p => vel C μ p - vel C μ pb) '' Out) := by
      intro y
      have := (Submodule.span_le.2 hD) (sphere_patch_span hd hps0 hδ y)
      exact this
    have hz1 : z 1 = (-(e1 / e2)) • z 0 := by
      have h3 : z 1 - (-(e1 / e2)) • z 0 = (1 / e2) • (e1 • z 0 + e2 • z 1) := by
        rw [smul_add, smul_smul, smul_smul, show 1 / e2 * e2 = 1 by field_simp, one_smul,
          neg_smul, sub_neg_eq_add, show 1 / e2 * e1 = e1 / e2 by ring]
        abel
      rw [hz, smul_zero] at h3
      exact sub_eq_zero.1 h3
    have hzeq : z = Ψ ((e1 / C ^ 2) • z 0) := by
      funext i
      fin_cases i
      · simp only [Fin.zero_eta]
        rw [hΨ0, smul_smul, show C ^ 2 / e1 * (e1 / C ^ 2) = 1 by field_simp, one_smul]
      · simp only [Fin.mk_one]
        rw [hΨ1, smul_smul, hz1]
        congr 1
        field_simp
    rw [hzeq]
    exact hall _

/-! ## Axioms -/

#print axioms eps_sq
#print axioms eps_pos
#print axioms mul_norm_lt_eps
#print axioms eps_eq_of_sq
#print axioms eps_congr_norm
#print axioms eps_lt_of_norm_lt
#print axioms norm_sq_orth
#print axioms norm_eq_of_sq_eq
#print axioms norm_eq_of_sq_eq'
#print axioms norm_circ
#print axioms circ_sub
#print axioms norm_circ_sub_le
#print axioms IsPolyFn.add
#print axioms IsPolyFn.mul
#print axioms IsPolyFn.eq_zero_of_infinite
#print axioms isPolyFn_aff_circ
#print axioms isPolyFn_prod_circ
#print axioms exists_circ
#print axioms circle_ext
#print axioms exists_across_norm
#print axioms sphere_ext
#print axioms sphere_patch_span
#print axioms norm_sq_add_smul
#print axioms boost_pos
#print axioms fwd_eps
#print axioms inv_boost
#print axioms pair_zero
#print axioms pair_moving
#print axioms sum_update_univ
#print axioms sum_update_two
#print axioms pair_update_mem
#print axioms pair_hconst
#print axioms exists_vel_ne
#print axioms exists_good_pair
#print axioms span_every_direction
#print axioms span_confined_two_parts

end Proofs.General.Span
