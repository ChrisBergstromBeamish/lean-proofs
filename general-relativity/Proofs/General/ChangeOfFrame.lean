import Mathlib
import Proofs.SR.FromConservation

/-!
# General/ChangeOfFrame: the change of frame in every direction, and the turn angle (2.4)

Module `Proofs.General.ChangeOfFrame`. Imports Mathlib and `Proofs.SR.FromConservation` (the root's
`gam` and its five helpers `gam_pos`, `gam_sq`, `coeff_eq_gam`, `compose_inside`, `gam_compose`, the
holder of `gam` in this root: the proof file below copied them byte for byte from there, so they are
used from there and not copied again).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (the premises these touch, as DERIVE-HAND-C4's Rule 8 paragraphs name them; IMPORT, comparison side, never a premise here). For row 50: special relativity's global inertial frames (one linear change of coordinates over all of space and time), and general relativity's local clause A2 in its region form ("in a small freely falling laboratory special relativity holds"). One linear change across a region holds exactly where the clocks of one make at rest at its places keep one rate, that is where the integral of f · dr between every two of its places is zero (`same_clock_iff_fdr_integral_zero`); where a force acts, general relativity uses A2 to first order in the laboratory's size, an approximation, and the proof gate admits none; here the content is exact at each event. For the angle (2.4): the textbook's turn (the Thomas–Wigner turn; comparison only), whose premise is the textbook group itself; the turn exists exactly when `κ > 0` and the lines differ, and `κ > 0` rests on A3-M, not on any statement about light. The burden is on the premises.

Placed from `<scratch root>\prove_row50\Row50Angle.lean` (PROVE-ROW-50; its
independent check `reviews\CHECK-PROVE-ROW-50.md`: R573 PASS (place), R574 PASS (place)), in the plan's
order: the angle section first (it calls none of row 50's statements), then row 50 with its guard.
The definitions `formK`, `alongLine`, `turnOf`, `addVel` are copied byte for byte from that file
(itself byte for byte from `theory_repo\freeze_cores\Round2_HandC4Core.lean`, lines 26 to 66); the
steps are copied word for word. Not placed here: `c4_hypotheses_jointly_met` (the guard for `κ > 0`
only; `c4_hypotheses_met_every_kappa`, every `κ ≥ 0`, is placed) and the three witnesses with three
distance coordinates (`turn_angle_witness`, `row50_witness`, `row50_witness_conclusion`): each is an
instance of a guard placed here, which shows the hypotheses met in every finite-dimensional space.

* **`turn_angle_every_direction`** (register row R574): the angle (2.4) with its sense.
* **`change_of_frame_every_direction`** (register row R573; FROZEN.json row 50): C4, (i) to (v).
* Steps carried with them, among them `addVel_line` (FROZEN.json row 51, called by `dep_comp`), and
  the guards `turn_angle_hypotheses_met`, `c4_hypotheses_met_every_kappa`.
-/

namespace Proofs.General.ChangeOfFrame

open Proofs.SR.FromConservation

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The form `t² − κ|x|²` of the readings `(t, x)` of a step at one event. A definition. -/
noncomputable def formK (κ : ℝ) (X : ℝ × E) : ℝ := X.1 ^ 2 - κ * ‖X.2‖ ^ 2

/-- The change along the line of `u`. A definition (copied from `C4Proofs.lean`). -/
noncomputable def alongLine (κ : ℝ) (u : E) : ℝ × E →ₗ[ℝ] ℝ × E where
  toFun X := (gam κ ‖u‖ * (X.1 - κ * inner ℝ u X.2),
    X.2 + (κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) * inner ℝ u X.2) • u - (gam κ ‖u‖ * X.1) • u)
  map_add' X Y := by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, Prod.mk_add_mk]
    congr 1
    · ring
    · rw [mul_add, add_smul, mul_add, add_smul]
      abel
  map_smul' r X := by
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, RingHom.id_apply, Prod.smul_mk,
      smul_eq_mul]
    congr 1
    · ring
    · rw [smul_sub, smul_add, smul_smul, smul_smul]
      congr 2 <;> ring_nf

/-- A turn of the axes, with or without a reversal: `(t, x) ↦ (t, Q x)`. A definition. -/
noncomputable def turnOf (Q : E ≃ₗᵢ[ℝ] E) : ℝ × E →ₗ[ℝ] ℝ × E :=
  LinearMap.prodMap LinearMap.id Q.toLinearIsometry.toLinearMap

/-- The composition of velocities in every direction. A definition. -/
noncomputable def addVel (κ : ℝ) (u₁ u₂ : E) : E :=
  (1 + κ * inner ℝ u₁ u₂)⁻¹ • (u₁ + (gam κ ‖u₁‖)⁻¹ • u₂ +
    (κ * gam κ ‖u₁‖ / (1 + gam κ ‖u₁‖) * inner ℝ u₁ u₂) • u₁)


/-! ## Basic facts -/

theorem alongLine_apply (κ : ℝ) (u : E) (X : ℝ × E) :
    alongLine κ u X = (gam κ ‖u‖ * (X.1 - κ * inner ℝ u X.2),
      X.2 + (κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) * inner ℝ u X.2) • u -
        (gam κ ‖u‖ * X.1) • u) := rfl

theorem turnOf_apply (Q : E ≃ₗᵢ[ℝ] E) (X : ℝ × E) : turnOf Q X = (X.1, Q X.2) := rfl

theorem gfacts {κ : ℝ} {u : E} (h : κ * ‖u‖ ^ 2 < 1) :
    0 < gam κ ‖u‖ ∧ gam κ ‖u‖ ^ 2 * (1 - κ * ‖u‖ ^ 2) = 1 ∧
    κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) * ‖u‖ ^ 2 = gam κ ‖u‖ - 1 ∧
    κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) * (1 + gam κ ‖u‖) = κ * gam κ ‖u‖ ^ 2 := by
  have hpos := gam_pos h
  have hsq := gam_sq h
  have h1 : 1 + gam κ ‖u‖ ≠ 0 := by positivity
  refine ⟨hpos, hsq, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_eq_iff h1]
    linear_combination (-1) * hsq
  · field_simp

theorem gam_zero_kappa (v : ℝ) : gam 0 v = 1 := by
  simp [gam]

/-- The change at `-u` undoes the change at `u`. -/
theorem alongLine_neg_comp {κ : ℝ} {u : E} (h : κ * ‖u‖ ^ 2 < 1) :
    alongLine κ (-u) ∘ₗ alongLine κ u = LinearMap.id := by
  obtain ⟨hγ, hsq, hk, hk2⟩ := gfacts h
  refine LinearMap.ext fun X => ?_
  obtain ⟨t, x⟩ := X
  simp only [LinearMap.comp_apply, alongLine_apply, norm_neg, LinearMap.id_apply, inner_neg_left,
    inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  generalize κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) = k at *
  generalize gam κ ‖u‖ = γ at *
  generalize inner ℝ u x = a
  refine Prod.ext ?_ ?_
  · simp only
    linear_combination t * hsq + γ * κ * a * hk
  · simp only
    linear_combination (norm := module) (a * hk2 + k * a * hk - γ * t * hk) • u

/-- The change along a line keeps `t² − κ|x|²`. -/
theorem alongLine_formK {κ : ℝ} {u : E} (h : κ * ‖u‖ ^ 2 < 1) (X : ℝ × E) :
    formK κ (alongLine κ u X) = formK κ X := by
  obtain ⟨hγ, hsq, hk, hk2⟩ := gfacts h
  obtain ⟨t, x⟩ := X
  simp only [formK, alongLine_apply]
  have e : x + (κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) * inner ℝ u x) • u - (gam κ ‖u‖ * t) • u =
      x + (κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) * inner ℝ u x - gam κ ‖u‖ * t) • u := by
    rw [sub_smul, add_sub_assoc]
  rw [e, norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_comm u x]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  generalize κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) = k at *
  generalize gam κ ‖u‖ = γ at *
  generalize inner ℝ u x = a
  linear_combination t ^ 2 * hsq - κ * a ^ 2 * hk2 - κ * k * a ^ 2 * hk + 2 * κ * a * γ * t * hk

theorem alongLine_one (κ : ℝ) (u : E) :
    alongLine κ u (1, 0) = (gam κ ‖u‖, -(gam κ ‖u‖ • u)) := by
  simp [alongLine_apply]

/-- The change along the line of `-w` reads the first frame's tick as `γ (1, w)`. -/
theorem alongLine_neg_one (κ : ℝ) (w : E) :
    alongLine κ (-w) (1, 0) = (gam κ ‖w‖, gam κ ‖w‖ • w) := by
  simp [alongLine_apply]

/-- The frame moving at `w` reads its own tick `γ (1, w)` (read by the first frame) as `(1, 0)`. -/
theorem alongLine_gam_point {κ : ℝ} {w : E} (h : κ * ‖w‖ ^ 2 < 1) :
    alongLine κ w (gam κ ‖w‖, gam κ ‖w‖ • w) = (1, 0) := by
  obtain ⟨hγ, hsq, hk, hk2⟩ := gfacts h
  simp only [alongLine_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  generalize κ * gam κ ‖w‖ ^ 2 / (1 + gam κ ‖w‖) = k at *
  generalize gam κ ‖w‖ = γ at *
  refine Prod.ext ?_ ?_
  · simp only
    linear_combination hsq
  · simp only
    linear_combination (norm := module) (γ * hk) • w

theorem turnOf_formK (κ : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (X : ℝ × E) :
    formK κ (turnOf Q X) = formK κ X := by
  simp [formK, turnOf_apply]

theorem turnOf_one (Q : E ≃ₗᵢ[ℝ] E) : turnOf Q (1, 0) = (1, 0) := by
  simp [turnOf_apply]

theorem turnOf_refl : turnOf (LinearIsometryEquiv.refl ℝ E) = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  simp [turnOf_apply]

theorem turnOf_comp_symm (Q : E ≃ₗᵢ[ℝ] E) : turnOf Q ∘ₗ turnOf Q.symm = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  simp [turnOf_apply]

theorem turnOf_injective_param {Q Q' : E ≃ₗᵢ[ℝ] E} (h : turnOf Q = turnOf Q') : Q = Q' := by
  ext x
  have := congrArg (fun c => (c (0, x)).2) h
  simpa [turnOf_apply] using this

/-- (1.1): a turn carries the change along `u` to the change along `Q u`. -/
theorem turn_conj (κ : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (u : E) :
    turnOf Q ∘ₗ alongLine κ u ∘ₗ turnOf Q.symm = alongLine κ (Q u) := by
  refine LinearMap.ext fun X => ?_
  obtain ⟨t, y⟩ := X
  have hi : inner ℝ u (Q.symm y) = inner ℝ (Q u) y := by
    rw [← LinearIsometryEquiv.inner_map_map Q u (Q.symm y), LinearIsometryEquiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, turnOf_apply, alongLine_apply, LinearIsometryEquiv.norm_map, hi,
    map_sub, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]

/-- Step 1's reflection: a turn (a reversal) that takes `‖u‖ e` to `u`. -/
theorem exists_turn_to {e : E} (he : ‖e‖ = 1) {u : E} (hu : u ≠ 0) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, Q (‖u‖ • e) = u := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnorm : ‖e‖ = ‖‖u‖⁻¹ • u‖ := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  refine ⟨(ℝ ∙ (e - ‖u‖⁻¹ • u))ᗮ.reflection, ?_⟩
  rw [map_smul, Submodule.reflection_sub hnorm, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem gam_norm_smul_unit (κ v : ℝ) {e : E} (he : ‖e‖ = 1) : gam κ ‖v • e‖ = gam κ v := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  unfold gam
  rw [sq_abs]

theorem alongLine_zero (κ : ℝ) : alongLine κ (0 : E) = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  simp [alongLine_apply, gam]

/-- (iii) from `hSR1`, `hturn`, `hcomp`: the change along every line is in `𝒞`. -/
theorem every_line_in {κ : ℝ} (𝒞 : Set (ℝ × E →ₗ[ℝ] ℝ × E)) {e : E} (he : ‖e‖ = 1)
    (hSR1 : ∀ v : ℝ, κ * v ^ 2 < 1 → alongLine κ (v • e) ∈ 𝒞)
    (hturn : ∀ Q : E ≃ₗᵢ[ℝ] E, turnOf Q ∈ 𝒞)
    (hcomp : ∀ c₁ ∈ 𝒞, ∀ c₂ ∈ 𝒞, c₂ ∘ₗ c₁ ∈ 𝒞) :
    ∀ u : E, κ * ‖u‖ ^ 2 < 1 → alongLine κ u ∈ 𝒞 := by
  intro u hu
  by_cases h0 : u = 0
  · have := hSR1 0 (by simp)
    simpa [h0] using this
  · obtain ⟨Q, hQ⟩ := exists_turn_to he h0
    have hline := hSR1 ‖u‖ hu
    have h1 := hcomp _ (hturn Q.symm) _ hline
    have h2 := hcomp _ h1 _ (hturn Q)
    have e2 : turnOf Q ∘ₗ (alongLine κ (‖u‖ • e) ∘ₗ turnOf Q.symm) = alongLine κ u := by
      rw [turn_conj, hQ]
    rwa [e2] at h2


theorem alongLine_comp_neg {κ : ℝ} {u : E} (h : κ * ‖u‖ ^ 2 < 1) :
    alongLine κ u ∘ₗ alongLine κ (-u) = LinearMap.id := by
  have h' : κ * ‖-u‖ ^ 2 < 1 := by rwa [norm_neg]
  simpa using alongLine_neg_comp h'

theorem formK_add (κ : ℝ) (X Y : ℝ × E) :
    formK κ (X + Y) = formK κ X + formK κ Y + 2 * (X.1 * Y.1 - κ * inner ℝ X.2 Y.2) := by
  simp only [formK, Prod.fst_add, Prod.snd_add, norm_add_sq_real]
  ring

theorem keeps_bilin {κ : ℝ} {c : ℝ × E →ₗ[ℝ] ℝ × E} (hc : ∀ X, formK κ (c X) = formK κ X)
    (X Y : ℝ × E) :
    (c X).1 * (c Y).1 - κ * inner ℝ (c X).2 (c Y).2 = X.1 * Y.1 - κ * inner ℝ X.2 Y.2 := by
  have h := hc (X + Y)
  rw [map_add, formK_add, formK_add, hc X, hc Y] at h
  linarith

/-- A form keeper that fixes the time axis is a turn (`κ > 0`, finite dimension). -/
theorem fix_time [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 < κ) {c : ℝ × E →ₗ[ℝ] ℝ × E}
    (hc : ∀ X, formK κ (c X) = formK κ X) (h1 : c (1, 0) = (1, 0)) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, c = turnOf Q := by
  have ht : ∀ x : E, (c (0, x)).1 = 0 := by
    intro x
    have := keeps_bilin hc (0, x) (1, 0)
    rw [h1] at this
    simpa using this
  let Ql : E →ₗ[ℝ] E := LinearMap.snd ℝ ℝ E ∘ₗ c ∘ₗ LinearMap.inr ℝ ℝ E
  have hcx : ∀ x, c (0, x) = (0, Ql x) := fun x => Prod.ext (ht x) rfl
  have hnorm : ∀ x, ‖Ql x‖ = ‖x‖ := by
    intro x
    have h0 := hc (0, x)
    rw [hcx x] at h0
    simp only [formK] at h0
    have h2 : ‖Ql x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h3 : κ * ‖Ql x‖ ^ 2 = κ * ‖x‖ ^ 2 := by linarith
      exact mul_left_cancel₀ hκ.ne' h3
    rw [← Real.sqrt_sq (norm_nonneg (Ql x)), h2, Real.sqrt_sq (norm_nonneg x)]
  let Li : E →ₗᵢ[ℝ] E := { Ql with norm_map' := hnorm }
  refine ⟨Li.toLinearIsometryEquiv rfl, LinearMap.ext fun X => ?_⟩
  obtain ⟨t, x⟩ := X
  have hX : ((t, x) : ℝ × E) = t • ((1 : ℝ), (0 : E)) + (0, x) := by simp
  rw [hX, map_add, map_smul, h1, hcx]
  simp [turnOf_apply, Li]

/-- The polar form at a given preimage of the time axis (`κ > 0`, finite dimension). -/
theorem polar_at [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 < κ) {c : ℝ × E →ₗ[ℝ] ℝ × E}
    (hc : ∀ X, formK κ (c X) = formK κ X) {s : ℝ} (hs : 0 < s) {w : E}
    (hcw : c (s, s • w) = (1, 0)) :
    κ * ‖w‖ ^ 2 < 1 ∧ gam κ ‖w‖ = s ∧ ∃ Q : E ≃ₗᵢ[ℝ] E, c = turnOf Q ∘ₗ alongLine κ w := by
  have hn : ‖s • w‖ = s * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hF := hc (s, s • w)
  rw [hcw] at hF
  simp only [formK, hn, norm_zero] at hF
  have hF' : s ^ 2 * (1 - κ * ‖w‖ ^ 2) = 1 := by linear_combination (-1 : ℝ) * hF
  have hs2 : 0 < s ^ 2 := by positivity
  have hlt : κ * ‖w‖ ^ 2 < 1 := by
    by_contra hge
    push Not at hge
    have : s ^ 2 * (1 - κ * ‖w‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs2.le (by linarith)
    linarith
  have hg : gam κ ‖w‖ = s := by
    have h1 : 1 - κ * ‖w‖ ^ 2 = (s⁻¹) ^ 2 := by
      field_simp
      linarith
    unfold gam
    rw [h1, Real.sqrt_sq (by positivity), one_div, inv_inv]
  refine ⟨hlt, hg, ?_⟩
  have hd : ∀ X, formK κ ((c ∘ₗ alongLine κ (-w)) X) = formK κ X := by
    intro X
    rw [LinearMap.comp_apply, hc, alongLine_formK (by rwa [norm_neg])]
  have hd1 : (c ∘ₗ alongLine κ (-w)) (1, 0) = (1, 0) := by
    rw [LinearMap.comp_apply, alongLine_neg_one, hg, hcw]
  obtain ⟨Q, hQ⟩ := fix_time hκ hd hd1
  refine ⟨Q, ?_⟩
  calc c = c ∘ₗ (alongLine κ (-w) ∘ₗ alongLine κ w) := by
        rw [alongLine_neg_comp hlt, LinearMap.comp_id]
    _ = (c ∘ₗ alongLine κ (-w)) ∘ₗ alongLine κ w := by rw [LinearMap.comp_assoc]
    _ = turnOf Q ∘ₗ alongLine κ w := by rw [hQ]

/-- The polar form (3.3): a linear form keeper with a positive time part of `c (1, 0)` is
`turnOf Q ∘ alongLine w` (`κ > 0`, finite dimension). -/
theorem polar [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 < κ) {c : ℝ × E →ₗ[ℝ] ℝ × E}
    (hc : ∀ X, formK κ (c X) = formK κ X) (hpos : 0 < (c (1, 0)).1) :
    ∃ w : E, κ * ‖w‖ ^ 2 < 1 ∧ ∃ Q : E ≃ₗᵢ[ℝ] E, c = turnOf Q ∘ₗ alongLine κ w := by
  have hinj : Function.Injective c := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have h1 := keeps_bilin hc X (X.1, 0)
    have h2 := keeps_bilin hc X (0, X.2)
    rw [hX] at h1 h2
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, inner_zero_left, mul_zero, sub_zero,
      inner_zero_right, zero_sub] at h1 h2
    have hx1 : X.1 = 0 := by nlinarith
    have hx2 : inner ℝ X.2 X.2 = 0 := by
      have : κ * inner ℝ X.2 X.2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hκ.ne'
      · exact h
    exact Prod.ext hx1 (inner_self_eq_zero.mp hx2)
  obtain ⟨X₀, hX₀⟩ := (LinearMap.injective_iff_surjective.mp hinj) (1, 0)
  have hs : X₀.1 = (c (1, 0)).1 := by
    have := keeps_bilin hc X₀ (1, 0)
    rw [hX₀] at this
    simp only [one_mul, inner_zero_left, mul_zero, sub_zero, inner_zero_right, mul_one] at this
    exact this.symm
  have hs0 : 0 < X₀.1 := hs ▸ hpos
  have hX : ((X₀.1, X₀.1 • (X₀.1⁻¹ • X₀.2)) : ℝ × E) = X₀ := by
    rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hcw : c (X₀.1, X₀.1 • (X₀.1⁻¹ • X₀.2)) = (1, 0) := by rw [hX, hX₀]
  obtain ⟨hlt, -, Q, hQ⟩ := polar_at hκ hc hs0 hcw
  exact ⟨_, hlt, Q, hQ⟩

/-- `1 + κ u₁·u₂ > 0` below the ceiling (Cauchy–Schwarz). -/
theorem one_add_pos {κ : ℝ} (hκ : 0 ≤ κ) {u₁ u₂ : E} (h₁ : κ * ‖u₁‖ ^ 2 < 1)
    (h₂ : κ * ‖u₂‖ ^ 2 < 1) : 0 < 1 + κ * inner ℝ u₁ u₂ := by
  have hcs := abs_real_inner_le_norm u₁ u₂
  have h2 : (inner ℝ u₁ u₂) ^ 2 ≤ (‖u₁‖ * ‖u₂‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have ha : 0 ≤ κ * ‖u₁‖ ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have hb : 0 ≤ κ * ‖u₂‖ ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have h3 : (κ * inner ℝ u₁ u₂) ^ 2 < 1 := by
    have h4 : (κ * inner ℝ u₁ u₂) ^ 2 ≤ (κ * (‖u₁‖ * ‖u₂‖)) ^ 2 := by
      rw [mul_pow, mul_pow κ]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg κ)
    have h5 : (κ * ‖u₁‖ ^ 2) * (κ * ‖u₂‖ ^ 2) < 1 := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 h₂.le)]
    have e : (κ * (‖u₁‖ * ‖u₂‖)) ^ 2 = (κ * ‖u₁‖ ^ 2) * (κ * ‖u₂‖ ^ 2) := by ring
    linarith
  nlinarith [sq_nonneg (1 + κ * inner ℝ u₁ u₂)]

/-- The change along `u₂` after the change along `u₁` reads `s (1, addVel)` as `(1, 0)`, with
`s = γ₁ γ₂ (1 + κ u₁·u₂)`. -/
theorem comp_preimage {κ : ℝ} (hκ : 0 ≤ κ) {u₁ u₂ : E} (h₁ : κ * ‖u₁‖ ^ 2 < 1)
    (h₂ : κ * ‖u₂‖ ^ 2 < 1) :
    (alongLine κ u₂ ∘ₗ alongLine κ u₁)
      (gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂),
       (gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) • addVel κ u₁ u₂) = (1, 0) := by
  have hp := one_add_pos hκ h₁ h₂
  obtain ⟨hγ1, hsq1, hk1, hk21⟩ := gfacts h₁
  have hX : ((gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂),
       (gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) • addVel κ u₁ u₂) : ℝ × E)
      = alongLine κ (-u₁) (alongLine κ (-u₂) (1, 0)) := by
    rw [alongLine_neg_one]
    simp only [alongLine_apply, norm_neg, inner_neg_left, real_inner_smul_right, addVel]
    have ha : (1 + κ * inner ℝ u₁ u₂) * (1 + κ * inner ℝ u₁ u₂)⁻¹ = 1 :=
      mul_inv_cancel₀ hp.ne'
    have hb : gam κ ‖u₁‖ * (gam κ ‖u₁‖)⁻¹ = 1 := mul_inv_cancel₀ hγ1.ne'
    generalize (1 + κ * inner ℝ u₁ u₂)⁻¹ = P at *
    generalize (gam κ ‖u₁‖)⁻¹ = I at *
    generalize gam κ ‖u₂‖ = γ₂
    generalize inner ℝ u₁ u₂ = d at *
    generalize gam κ ‖u₁‖ = γ₁ at *
    refine Prod.ext ?_ ?_
    · simp only
      ring
    · simp only
      linear_combination (norm := module)
        (γ₁ * γ₂ * ha + κ * γ₁ ^ 2 * γ₂ * d * (1 + γ₁)⁻¹ * ha) • u₁ +
        (γ₂ * γ₁ * I * ha + γ₂ * hb) • u₂
  rw [hX, LinearMap.comp_apply, ← LinearMap.comp_apply (alongLine κ u₁) (alongLine κ (-u₁)),
    alongLine_comp_neg h₁, LinearMap.id_apply,
    ← LinearMap.comp_apply (alongLine κ u₂) (alongLine κ (-u₂)), alongLine_comp_neg h₂,
    LinearMap.id_apply]


/-- A change along the line of a unit `e`, in the line's own terms. -/
theorem alongLine_line {κ v : ℝ} {e : E} (he : ‖e‖ = 1) (h : κ * v ^ 2 < 1) (t : ℝ) (x : E) :
    alongLine κ (v • e) (t, x) = (gam κ v * (t - κ * v * inner ℝ e x),
      x + ((gam κ v - 1) * inner ℝ e x - gam κ v * t * v) • e) := by
  have hn : ‖v • e‖ ^ 2 = v ^ 2 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have h' : κ * ‖v • e‖ ^ 2 < 1 := by rwa [hn]
  obtain ⟨hγ, hsq, hk, hk2⟩ := gfacts h'
  rw [hn, gam_norm_smul_unit κ v he] at hk
  simp only [alongLine_apply, gam_norm_smul_unit κ v he, real_inner_smul_left]
  generalize κ * gam κ v ^ 2 / (1 + gam κ v) = k at *
  generalize gam κ v = γ at *
  generalize inner ℝ e x = ξ
  refine Prod.ext ?_ ?_
  · simp only
    ring
  · simp only
    linear_combination (norm := module) (ξ * hk) • e

/-- **A step of row 50** (FROZEN.json row 51; the project manager's decision of 6 December 2026, 06:41 PST: a STEP inside row 50's proof, gate point 7, called by `dep_comp`; not a one-line instance of row 50, which assumes finite dimension and says nothing of `addVel` on one line). Along one line, for every `κ ≥ 0` and every unit `e`: SR-L7's composition, and no turn. Mathematics. -/
theorem addVel_line (κ : ℝ) (hκ : 0 ≤ κ) (e : E) (he : ‖e‖ = 1) (v₁ v₂ : ℝ)
    (h₁ : κ * v₁ ^ 2 < 1) (h₂ : κ * v₂ ^ 2 < 1) :
    addVel κ (v₁ • e) (v₂ • e) = ((v₁ + v₂) / (1 + κ * v₁ * v₂)) • e ∧
      alongLine κ (v₂ • e) ∘ₗ alongLine κ (v₁ • e) =
        alongLine κ (((v₁ + v₂) / (1 + κ * v₁ * v₂)) • e) := by
  obtain ⟨hp, h₃⟩ := compose_inside κ v₁ v₂ hκ h₁ h₂
  have hg3 := gam_compose κ v₁ v₂ hκ h₁ h₂
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hγ1 := gam_pos h₁
  have hsq1 := gam_sq h₁
  constructor
  · have hs : (gam κ v₁)⁻¹ + κ * gam κ v₁ / (1 + gam κ v₁) * v₁ ^ 2 = 1 := by
      have h1 : 1 + gam κ v₁ ≠ 0 := by positivity
      field_simp
      linear_combination (-1 : ℝ) * hsq1
    simp only [addVel, gam_norm_smul_unit κ v₁ he, real_inner_smul_left, real_inner_smul_right,
      hee]
    have hP : (1 + κ * (v₂ * (v₁ * 1)))⁻¹ = (1 + κ * v₁ * v₂)⁻¹ := by ring
    rw [hP]
    linear_combination (norm := module) ((1 + κ * v₁ * v₂)⁻¹ * v₂ * hs) • e
  · refine LinearMap.ext fun X => ?_
    obtain ⟨t, x⟩ := X
    rw [LinearMap.comp_apply, alongLine_line he h₁, alongLine_line he h₂, alongLine_line he h₃, hg3]
    simp only [inner_add_right, real_inner_smul_right, hee]
    have hv3 : (v₁ + v₂) / (1 + κ * v₁ * v₂) * (1 + κ * v₁ * v₂) = v₁ + v₂ :=
      div_mul_cancel₀ _ hp.ne'
    generalize (v₁ + v₂) / (1 + κ * v₁ * v₂) = v₃ at *
    generalize gam κ v₁ = γ₁ at *
    generalize gam κ v₂ = γ₂ at *
    generalize inner ℝ e x = ξ
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination (γ₁ * γ₂ * κ * ξ) * hv3
    · simp only
      linear_combination (norm := module) (γ₁ * γ₂ * t * hv3) • e

/-- Two changes along one line (or with one of them zero) make one change, with no turn. -/
theorem dep_comp {κ : ℝ} (hκ : 0 ≤ κ) {u₁ u₂ : E} (h₁ : κ * ‖u₁‖ ^ 2 < 1)
    (h₂ : κ * ‖u₂‖ ^ 2 < 1) (hdep : ∃ r : ℝ, u₂ = r • u₁ ∨ u₁ = r • u₂) :
    alongLine κ u₂ ∘ₗ alongLine κ u₁ = alongLine κ (addVel κ u₁ u₂) := by
  have key : ∀ (e : E), ‖e‖ = 1 → ∀ a b : ℝ, κ * a ^ 2 < 1 → κ * b ^ 2 < 1 →
      alongLine κ (b • e) ∘ₗ alongLine κ (a • e) = alongLine κ (addVel κ (a • e) (b • e)) := by
    intro e he a b ha hb
    obtain ⟨h1, h2⟩ := addVel_line κ hκ e he a b ha hb
    rw [h1, h2]
  have hzero : addVel κ (0 : E) 0 = 0 := by simp [addVel]
  obtain ⟨r, hr | hr⟩ := hdep
  · by_cases hu : u₁ = 0
    · have hu2 : u₂ = 0 := by rw [hr, hu, smul_zero]
      rw [hu, hu2, hzero, alongLine_zero, LinearMap.id_comp]
    · obtain ⟨e, he_def⟩ : ∃ e : E, e = ‖u₁‖⁻¹ • u₁ := ⟨_, rfl⟩
      have hn : ‖u₁‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have he : ‖e‖ = 1 := by rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have hu1 : u₁ = ‖u₁‖ • e := by rw [he_def, smul_smul, mul_inv_cancel₀ hn, one_smul]
      have hu2 : u₂ = (r * ‖u₁‖) • e := by
        rw [hr, he_def, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
      have hb : κ * (r * ‖u₁‖) ^ 2 < 1 := by
        have h3 : ‖u₂‖ = |r| * ‖u₁‖ := by rw [hr, norm_smul, Real.norm_eq_abs]
        rw [h3, mul_pow, sq_abs] at h₂
        rwa [mul_pow]
      have := key e he ‖u₁‖ (r * ‖u₁‖) h₁ hb
      rw [← hu1, ← hu2] at this
      exact this
  · by_cases hu : u₂ = 0
    · have hu1 : u₁ = 0 := by rw [hr, hu, smul_zero]
      rw [hu, hu1, hzero, alongLine_zero, LinearMap.id_comp]
    · obtain ⟨e, he_def⟩ : ∃ e : E, e = ‖u₂‖⁻¹ • u₂ := ⟨_, rfl⟩
      have hn : ‖u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have he : ‖e‖ = 1 := by rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have hu2 : u₂ = ‖u₂‖ • e := by rw [he_def, smul_smul, mul_inv_cancel₀ hn, one_smul]
      have hu1 : u₁ = (r * ‖u₂‖) • e := by
        rw [hr, he_def, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
      have ha : κ * (r * ‖u₂‖) ^ 2 < 1 := by
        have h3 : ‖u₁‖ = |r| * ‖u₂‖ := by rw [hr, norm_smul, Real.norm_eq_abs]
        rw [h3, mul_pow, sq_abs] at h₁
        rwa [mul_pow]
      have := key e he (r * ‖u₂‖) ‖u₂‖ ha h₂
      rw [← hu1, ← hu2] at this
      exact this


/-- For `κ > 0`: if the two changes compose to one change along a line with no turn, the two
velocities lie on one line (or one is zero). -/
theorem no_turn_dep {κ : ℝ} (hκ : 0 < κ) {u₁ u₂ w : E}
    (h₁ : κ * ‖u₁‖ ^ 2 < 1) (h₂ : κ * ‖u₂‖ ^ 2 < 1)
    (hL : alongLine κ u₂ ∘ₗ alongLine κ u₁ = alongLine κ w) :
    ∃ r : ℝ, u₂ = r • u₁ ∨ u₁ = r • u₂ := by
  by_contra hnd
  have hu1 : u₁ ≠ 0 := fun h => hnd ⟨0, Or.inr (by rw [h, zero_smul])⟩
  have hu2 : u₂ ≠ 0 := fun h => hnd ⟨0, Or.inl (by rw [h, zero_smul])⟩
  obtain ⟨hγ1, hsq1, hk1, hk21⟩ := gfacts h₁
  obtain ⟨hγ2, hsq2, hk2, hk22⟩ := gfacts h₂
  have colL : ((alongLine κ u₂ ∘ₗ alongLine κ u₁) (1, 0)).2 =
      -(gam κ ‖u₁‖ • u₁) - (gam κ ‖u₂‖ * gam κ ‖u₁‖ +
        κ * gam κ ‖u₂‖ ^ 2 / (1 + gam κ ‖u₂‖) * gam κ ‖u₁‖ * inner ℝ u₁ u₂) • u₂ := by
    rw [LinearMap.comp_apply, alongLine_one, alongLine_apply]
    simp only [inner_neg_right, real_inner_smul_right, real_inner_comm u₁ u₂]
    module
  have rowL : ∀ x : E, ((alongLine κ u₂ ∘ₗ alongLine κ u₁) (0, x)).1 =
      -κ * inner ℝ (gam κ ‖u₂‖ • ((gam κ ‖u₁‖ +
        κ * gam κ ‖u₁‖ ^ 2 / (1 + gam κ ‖u₁‖) * inner ℝ u₁ u₂) • u₁ + u₂)) x := by
    intro x
    rw [LinearMap.comp_apply, alongLine_apply, alongLine_apply]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      inner_add_left, real_inner_comm u₁ u₂]
    ring
  have rowR : ∀ x : E, (alongLine κ w (0, x)).1 = -κ * inner ℝ (gam κ ‖w‖ • w) x := by
    intro x
    rw [alongLine_apply]
    simp only [real_inner_smul_left]
    ring
  have vB : gam κ ‖w‖ • w = gam κ ‖u₂‖ • ((gam κ ‖u₁‖ +
      κ * gam κ ‖u₁‖ ^ 2 / (1 + gam κ ‖u₁‖) * inner ℝ u₁ u₂) • u₁ + u₂) := by
    refine ext_inner_right ℝ fun x => ?_
    have h := (rowL x).symm.trans
      ((congrArg (fun c : ℝ × E →ₗ[ℝ] ℝ × E => (c (0, x)).1) hL).trans (rowR x))
    have hκ0 : -κ ≠ 0 := neg_ne_zero.mpr hκ.ne'
    exact (mul_left_cancel₀ hκ0 h).symm
  have vA : gam κ ‖w‖ • w = gam κ ‖u₁‖ • u₁ + (gam κ ‖u₂‖ * gam κ ‖u₁‖ +
        κ * gam κ ‖u₂‖ ^ 2 / (1 + gam κ ‖u₂‖) * gam κ ‖u₁‖ * inner ℝ u₁ u₂) • u₂ := by
    have hR : (alongLine κ w (1, 0)).2 = -(gam κ ‖w‖ • w) := by rw [alongLine_one]
    have h := colL.symm.trans
      ((congrArg (fun c : ℝ × E →ₗ[ℝ] ℝ × E => (c (1, 0)).2) hL).trans hR)
    linear_combination (norm := module) h
  have hk1pos : 0 < κ * gam κ ‖u₁‖ ^ 2 / (1 + gam κ ‖u₁‖) :=
    div_pos (mul_pos hκ (pow_pos hγ1 2)) (by linarith)
  have hk2pos : 0 < κ * gam κ ‖u₂‖ ^ 2 / (1 + gam κ ‖u₂‖) :=
    div_pos (mul_pos hκ (pow_pos hγ2 2)) (by linarith)
  generalize κ * gam κ ‖u₁‖ ^ 2 / (1 + gam κ ‖u₁‖) = k₁ at *
  generalize κ * gam κ ‖u₂‖ ^ 2 / (1 + gam κ ‖u₂‖) = k₂ at *
  generalize gam κ ‖u₁‖ = γ₁ at *
  generalize gam κ ‖u₂‖ = γ₂ at *
  generalize hd : inner ℝ u₁ u₂ = d at *
  have hcomb : (γ₂ * γ₁ + γ₂ * k₁ * d - γ₁) • u₁ + (γ₂ - γ₂ * γ₁ - k₂ * γ₁ * d) • u₂ = 0 := by
    linear_combination (norm := module) vA - vB
  have hb0 : γ₂ - γ₂ * γ₁ - k₂ * γ₁ * d = 0 := by
    by_contra hb
    apply hnd
    refine ⟨-(γ₂ * γ₁ + γ₂ * k₁ * d - γ₁) / (γ₂ - γ₂ * γ₁ - k₂ * γ₁ * d), Or.inl ?_⟩
    have hbu : (γ₂ - γ₂ * γ₁ - k₂ * γ₁ * d) • u₂ = -((γ₂ * γ₁ + γ₂ * k₁ * d - γ₁) • u₁) := by
      linear_combination (norm := module) hcomb
    calc u₂ = (γ₂ - γ₂ * γ₁ - k₂ * γ₁ * d)⁻¹ • ((γ₂ - γ₂ * γ₁ - k₂ * γ₁ * d) • u₂) := by
          rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = (-(γ₂ * γ₁ + γ₂ * k₁ * d - γ₁) / (γ₂ - γ₂ * γ₁ - k₂ * γ₁ * d)) • u₁ := by
          rw [hbu, smul_neg, smul_smul, ← neg_smul]
          congr 1
          ring
  have ha0 : γ₂ * γ₁ + γ₂ * k₁ * d - γ₁ = 0 := by
    rw [hb0, zero_smul, add_zero] at hcomb
    exact (smul_eq_zero.mp hcomb).resolve_right hu1
  have h1 : γ₂ * k₁ * d = -(γ₁ * k₂ * ‖u₂‖ ^ 2) := by linear_combination ha0 + γ₁ * hk2
  have h2 : γ₁ * k₂ * d = -(γ₂ * k₁ * ‖u₁‖ ^ 2) := by linear_combination -hb0 + γ₂ * hk1
  have h12 : (γ₁ * γ₂ * k₁ * k₂) * (d ^ 2 - ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2) = 0 := by
    linear_combination (γ₁ * k₂ * d) * h1 + (-(γ₁ * k₂ * ‖u₂‖ ^ 2)) * h2
  have hne : γ₁ * γ₂ * k₁ * k₂ ≠ 0 :=
    (mul_pos (mul_pos (mul_pos hγ1 hγ2) hk1pos) hk2pos).ne'
  have hd2 : d ^ 2 = (‖u₁‖ * ‖u₂‖) ^ 2 := by
    have := (mul_eq_zero.mp h12).resolve_left hne
    rw [mul_pow]
    linarith
  have hpos12 : 0 < ‖u₁‖ * ‖u₂‖ := mul_pos (norm_pos_iff.mpr hu1) (norm_pos_iff.mpr hu2)
  have habs : |d| = ‖u₁‖ * ‖u₂‖ := by
    rw [← Real.sqrt_sq_eq_abs, hd2, Real.sqrt_sq hpos12.le]
  have hone : |inner ℝ u₁ u₂ / (‖u₁‖ * ‖u₂‖)| = 1 := by
    rw [hd, abs_div, habs, abs_of_pos hpos12, div_self hpos12.ne']
  obtain ⟨-, r, -, hr⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff u₁ u₂).mp hone
  exact hnd ⟨r, Or.inl hr⟩


/-- The checker's addition (not a proposed freeze): `⇐` of the equivalence. If every member of
`𝒞` is a turn after a change along a line, then `hrest` and `hvel` hold. -/
theorem rest_vel_of_inside {κ : ℝ} (𝒞 : Set (ℝ × E →ₗ[ℝ] ℝ × E))
    (hin : ∀ c ∈ 𝒞, ∃ w : E, κ * ‖w‖ ^ 2 < 1 ∧ ∃ Q : E ≃ₗᵢ[ℝ] E,
      c = turnOf Q ∘ₗ alongLine κ w) :
    (∀ c ∈ 𝒞, (∃ a : ℝ, c (1, 0) = (a, 0)) → ∃ Q : E ≃ₗᵢ[ℝ] E, c = turnOf Q) ∧
    (∀ c ∈ 𝒞, ∃ w : E, κ * ‖w‖ ^ 2 < 1 ∧ ∃ a : ℝ, 0 < a ∧ c (a, a • w) = (1, 0)) := by
  constructor
  · rintro c hc ⟨a, ha⟩
    obtain ⟨w, hw, Q, rfl⟩ := hin c hc
    rw [LinearMap.comp_apply, alongLine_one, turnOf_apply] at ha
    have h2 := congrArg Prod.snd ha
    simp only [map_neg, map_smul, neg_eq_zero] at h2
    have hQw : Q w = 0 := (smul_eq_zero.mp h2).resolve_left (gam_pos hw).ne'
    have hw0 : w = 0 := Q.injective (hQw.trans (map_zero Q).symm)
    refine ⟨Q, ?_⟩
    rw [hw0, alongLine_zero, LinearMap.comp_id]
  · intro c hc
    obtain ⟨w, hw, Q, rfl⟩ := hin c hc
    exact ⟨w, hw, gam κ ‖w‖, gam_pos hw,
      by rw [LinearMap.comp_apply, alongLine_gam_point hw, turnOf_one]⟩

theorem turnOf_comp (Q Q' : E ≃ₗᵢ[ℝ] E) : turnOf Q ∘ₗ turnOf Q' = turnOf (Q'.trans Q) := by
  refine LinearMap.ext fun X => ?_
  simp [turnOf_apply]

/-- Two changes along lines: a change along one line and a turn (every `κ ≥ 0`). -/
theorem two_changes [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 ≤ κ) {u₁ u₂ : E}
    (h₁ : κ * ‖u₁‖ ^ 2 < 1) (h₂ : κ * ‖u₂‖ ^ 2 < 1) :
    κ * ‖addVel κ u₁ u₂‖ ^ 2 < 1 ∧ ∃ Q : E ≃ₗᵢ[ℝ] E,
      alongLine κ u₂ ∘ₗ alongLine κ u₁ = turnOf Q ∘ₗ alongLine κ (addVel κ u₁ u₂) := by
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨by simp, LinearIsometryEquiv.refl ℝ E, ?_⟩
    rw [turnOf_refl, LinearMap.id_comp]
    refine LinearMap.ext fun X => ?_
    obtain ⟨t, x⟩ := X
    simp only [LinearMap.comp_apply, alongLine_apply, addVel, gam_zero_kappa]
    refine Prod.ext ?_ ?_
    · simp only
      ring
    · simp only
      module
  · have hp := one_add_pos hκ h₁ h₂
    have hs0 : 0 < gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) :=
      mul_pos (mul_pos (gam_pos h₁) (gam_pos h₂)) hp
    have hkeep : ∀ X, formK κ ((alongLine κ u₂ ∘ₗ alongLine κ u₁) X) = formK κ X := by
      intro X
      rw [LinearMap.comp_apply, alongLine_formK h₂, alongLine_formK h₁]
    obtain ⟨hlt, -, Q, hQ⟩ := polar_at hpos hkeep hs0 (comp_preimage hκ h₁ h₂)
    exact ⟨hlt, Q, hQ⟩


/-! ## New steps: correction 10's three conjuncts of (iv) -/

/-- (2.3) and the ceiling, for every `κ ≥ 0` and in every real inner-product space: the composed
velocity has `κ|w|² < 1` and `γ(w) = γ₁γ₂(1 + κu₁·u₂)`. From `comp_preimage` and the kept form. -/
theorem addVel_inside_gam {κ : ℝ} (hκ : 0 ≤ κ) {u₁ u₂ : E} (h₁ : κ * ‖u₁‖ ^ 2 < 1)
    (h₂ : κ * ‖u₂‖ ^ 2 < 1) :
    κ * ‖addVel κ u₁ u₂‖ ^ 2 < 1 ∧
      gam κ ‖addVel κ u₁ u₂‖ = gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) := by
  have hp := one_add_pos hκ h₁ h₂
  have hs0 : 0 < gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) :=
    mul_pos (mul_pos (gam_pos h₁) (gam_pos h₂)) hp
  have hF : formK κ ((alongLine κ u₂ ∘ₗ alongLine κ u₁)
      (gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂),
       (gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) • addVel κ u₁ u₂)) =
      formK κ ((1, 0) : ℝ × E) := by
    rw [comp_preimage hκ h₁ h₂]
  rw [LinearMap.comp_apply, alongLine_formK h₂, alongLine_formK h₁] at hF
  simp only [formK, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, norm_zero] at hF
  have hsq : (gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) ^ 2 *
      (1 - κ * ‖addVel κ u₁ u₂‖ ^ 2) = 1 := by
    linear_combination hF
  obtain ⟨h0, hg⟩ := coeff_eq_gam _ κ _ hs0 hsq
  exact ⟨by linarith, hg.symm⟩

/-- A change along the line of `u` leaves `(0, z)` as it is when `z` is orthogonal to `u`. -/
theorem alongLine_perp (κ : ℝ) {u z : E} (hz : inner ℝ u z = 0) :
    alongLine κ u (0, z) = (0, z) := by
  simp [alongLine_apply, hz]

/-- The composed velocity is orthogonal to every `z` that is orthogonal to `u₁` and `u₂`. -/
theorem addVel_perp (κ : ℝ) {u₁ u₂ z : E} (h₁ : inner ℝ u₁ z = 0) (h₂ : inner ℝ u₂ z = 0) :
    inner ℝ (addVel κ u₁ u₂) z = 0 := by
  simp [addVel, inner_add_left, real_inner_smul_left, h₁, h₂]

/-- The determinant of a turn of the axes, read on the readings `(t, x)`, is that of the turn. -/
theorem det_turnOf [FiniteDimensional ℝ E] (Q : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det (turnOf Q) = LinearMap.det Q.toLinearMap := by
  unfold turnOf
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  rfl

/-- The determinant of the change along every line below the ceiling is one. The change is the
identity plus `A ∘ B`, with `B X = (X.1, u·X.2)` in `ℝ²`; by the Weinstein–Aronszajn identity its
determinant is that of the two-by-two matrix `[[γ, −γκ], [−γ|u|², 1 + k|u|²]]`, which is
`γ²(1 − κ|u|²) = 1`. Every κ (no sign is needed), every finite dimension. -/
theorem det_alongLine [FiniteDimensional ℝ E] {κ : ℝ} {u : E} (h : κ * ‖u‖ ^ 2 < 1) :
    LinearMap.det (alongLine κ u) = 1 := by
  obtain ⟨hγ, hsq, hk, hk2⟩ := gfacts h
  let B : ℝ × E →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun X => ![X.1, inner ℝ u X.2]
      map_add' := fun X Y => by
        ext i
        fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r X => by
        ext i
        fin_cases i <;> simp [inner_smul_right] }
  let A : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × E :=
    { toFun := fun p => ((gam κ ‖u‖ - 1) * p 0 - gam κ ‖u‖ * κ * p 1,
        (κ * gam κ ‖u‖ ^ 2 / (1 + gam κ ‖u‖) * p 1 - gam κ ‖u‖ * p 0) • u)
      map_add' := fun p q => by
        simp only [Pi.add_apply, Prod.mk_add_mk]
        congr 1
        · ring
        · rw [← add_smul]
          congr 1
          ring
      map_smul' := fun r p => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, smul_smul]
        congr 1
        · ring
        · congr 1
          ring }
  have hdec : alongLine κ u = LinearMap.id + A ∘ₗ B := by
    refine LinearMap.ext fun X => ?_
    obtain ⟨t, x⟩ := X
    simp only [alongLine_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      A, B, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · simp only
      ring
    · simp only
      module
  let b := Module.finBasis ℝ (ℝ × E)
  rw [hdec, ← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b (Pi.basisFun ℝ (Fin 2)) b, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp (Pi.basisFun ℝ (Fin 2)) b (Pi.basisFun ℝ (Fin 2)),
    LinearMap.toMatrix_eq_toMatrix', Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), LinearMap.toMatrix'_apply,
    LinearMap.comp_apply, A, B, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linear_combination gam κ ‖u‖ * hk + hsq

/-! ## The angle (2.4) with its sense (register row R574, frozen with row 50; placed first, as the plan orders)

Row 50's `obligation_in_words` (DERIVE-HAND-C4 line 441, word for word): "where u₁ and u₂ are
linearly independent and κ > 0, with α ∈ (0, π) the angle between them and
τᵢ = √κ γᵢ|uᵢ|/(1 + γᵢ), the Q of (iv) satisfies (Q û₁)·û₁ = cos θ and
(Q û₁)·û₂ = cos θ cos α + sin θ sin α, where θ ∈ [0, π) is fixed by
tan(θ/2) = τ₁τ₂ sin α/(1 + τ₁τ₂ cos α) (2.4); the second equation is the sense, from u₁ toward u₂."
-/

/-- A change along the line of `u₁`, on a reading whose distance part lies in the span of `u₁`
and `u₂`. -/
theorem alongLine_plane₁ (κ : ℝ) (u₁ u₂ : E) (t x y : ℝ) :
    alongLine κ u₁ (t, x • u₁ + y • u₂) =
      (gam κ ‖u₁‖ * (t - κ * (x * ‖u₁‖ ^ 2 + y * inner ℝ u₁ u₂)),
        (x + (κ * gam κ ‖u₁‖ ^ 2 / (1 + gam κ ‖u₁‖) * (x * ‖u₁‖ ^ 2 + y * inner ℝ u₁ u₂) -
          gam κ ‖u₁‖ * t)) • u₁ + y • u₂) := by
  rw [alongLine_apply]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine Prod.ext ?_ ?_
  · simp only
  · simp only
    module

/-- A change along the line of `u₂`, on a reading whose distance part lies in the span of `u₁`
and `u₂`. -/
theorem alongLine_plane₂ (κ : ℝ) (u₁ u₂ : E) (t x y : ℝ) :
    alongLine κ u₂ (t, x • u₁ + y • u₂) =
      (gam κ ‖u₂‖ * (t - κ * (x * inner ℝ u₁ u₂ + y * ‖u₂‖ ^ 2)),
        x • u₁ + (y + (κ * gam κ ‖u₂‖ ^ 2 / (1 + gam κ ‖u₂‖) *
          (x * inner ℝ u₁ u₂ + y * ‖u₂‖ ^ 2) - gam κ ‖u₂‖ * t)) • u₂) := by
  rw [alongLine_apply]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm u₁ u₂]
  refine Prod.ext ?_ ?_
  · simp only
  · simp only
    module

/-- The change along the line of `−(a u₁ + b u₂)`, with time factor `g`, on the reading `(0, u₁)`. -/
theorem alongLine_plane_neg (κ : ℝ) (u₁ u₂ : E) (a b g : ℝ)
    (hg : gam κ ‖a • u₁ + b • u₂‖ = g) :
    alongLine κ (-(a • u₁ + b • u₂)) (0, u₁) =
      (g * κ * (a * ‖u₁‖ ^ 2 + b * inner ℝ u₁ u₂),
        (1 + κ * g ^ 2 / (1 + g) * (a * ‖u₁‖ ^ 2 + b * inner ℝ u₁ u₂) * a) • u₁ +
          (κ * g ^ 2 / (1 + g) * (a * ‖u₁‖ ^ 2 + b * inner ℝ u₁ u₂) * b) • u₂) := by
  rw [alongLine_apply, norm_neg, hg]
  simp only [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm u₁ u₂]
  refine Prod.ext ?_ ?_
  · simp only
    ring
  · simp only
    module

/-- The composed velocity in the span of `u₁` and `u₂` (the definition `addVel`, regrouped). -/
theorem addVel_plane (κ : ℝ) (u₁ u₂ : E) :
    addVel κ u₁ u₂ =
      ((1 + κ * inner ℝ u₁ u₂)⁻¹ * (1 + κ * gam κ ‖u₁‖ / (1 + gam κ ‖u₁‖) * inner ℝ u₁ u₂)) • u₁ +
        ((1 + κ * inner ℝ u₁ u₂)⁻¹ * (gam κ ‖u₁‖)⁻¹) • u₂ := by
  unfold addVel
  module

/-- The turn of (iv) on `u₁`, in closed form, for every `κ > 0` and every `u₁`, `u₂` below the
ceiling (no independence needed): with `γᵢ = gam κ ‖uᵢ‖` and `s = γ₁γ₂(1 + κu₁·u₂)`,
`Q u₁ = ((γ₁ + γ₂)/(1 + s)) u₁ + (γ₂(γ₁ − 1)(1 + s + γ₁ + γ₂)/(γ₁(1 + γ₂)(1 + s))) u₂`. -/
theorem turn_on_first {κ : ℝ} (hκ : 0 < κ) {u₁ u₂ : E} (h₁ : κ * ‖u₁‖ ^ 2 < 1)
    (h₂ : κ * ‖u₂‖ ^ 2 < 1) {Q : E ≃ₗᵢ[ℝ] E}
    (hQ : alongLine κ u₂ ∘ₗ alongLine κ u₁ = turnOf Q ∘ₗ alongLine κ (addVel κ u₁ u₂)) :
    Q u₁ = ((gam κ ‖u₁‖ + gam κ ‖u₂‖) /
        (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂))) • u₁ +
      (gam κ ‖u₂‖ * (gam κ ‖u₁‖ - 1) *
          (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) + gam κ ‖u₁‖ + gam κ ‖u₂‖) /
        (gam κ ‖u₁‖ * (1 + gam κ ‖u₂‖) *
          (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)))) • u₂ := by
  obtain ⟨hlt, hgw⟩ := addVel_inside_gam hκ.le h₁ h₂
  have hT : turnOf Q = (alongLine κ u₂ ∘ₗ alongLine κ u₁) ∘ₗ alongLine κ (-(addVel κ u₁ u₂)) := by
    rw [hQ, LinearMap.comp_assoc, alongLine_comp_neg hlt, LinearMap.comp_id]
  have hQu : Q u₁ = ((alongLine κ u₂ ∘ₗ alongLine κ u₁)
      (alongLine κ (-(addVel κ u₁ u₂)) (0, u₁))).2 := by
    have h := congrArg (fun c : ℝ × E →ₗ[ℝ] ℝ × E => (c (0, u₁)).2) hT
    simpa [turnOf_apply] using h
  rw [addVel_plane] at hQu hgw
  rw [alongLine_plane_neg κ u₁ u₂ _ _ _ hgw, LinearMap.comp_apply, alongLine_plane₁,
    alongLine_plane₂] at hQu
  rw [hQu]
  have hg₁ := gam_pos h₁
  have hg₂ := gam_pos h₂
  have hsq₁ := gam_sq h₁
  have hsq₂ := gam_sq h₂
  have hd := one_add_pos hκ.le h₁ h₂
  have hs : 0 < 1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) := by positivity
  have hn₁ : ‖u₁‖ ^ 2 = (gam κ ‖u₁‖ ^ 2 - 1) / (κ * gam κ ‖u₁‖ ^ 2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-1 : ℝ) * hsq₁
  have hn₂ : ‖u₂‖ ^ 2 = (gam κ ‖u₂‖ ^ 2 - 1) / (κ * gam κ ‖u₂‖ ^ 2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-1 : ℝ) * hsq₂
  simp only
  rw [hn₁, hn₂]
  have hκ' : κ ≠ 0 := hκ.ne'
  have h1 : 1 + gam κ ‖u₁‖ ≠ 0 := by positivity
  have h2 : 1 + gam κ ‖u₂‖ ≠ 0 := by positivity
  generalize gam κ ‖u₁‖ = g₁ at *
  generalize gam κ ‖u₂‖ = g₂ at *
  generalize inner ℝ u₁ u₂ = d at *
  congr 2
  · field_simp
    ring
  · field_simp
    ring

/-- **The angle (2.4), with its sense** (register row R574; the words of row 50's `obligation_in_words`).
For every real inner-product space, every `κ > 0`, every linearly independent `u₁`, `u₂` below
the ceiling, and the turn `Q` of (iv) (any `Q` with `B(u₂)B(u₁) = R(Q)B(u₁ ⊕ u₂)`; it is unique):
with `α` the angle between `u₁` and `u₂` and `τᵢ = √κ γᵢ|uᵢ|/(1 + γᵢ)`, (a) `α ∈ (0, π)`;
(b) exactly one `θ ∈ [0, π)` has `tan(θ/2) = τ₁τ₂ sin α/(1 + τ₁τ₂ cos α)`; (c) for that `θ`,
`(Q û₁)·û₁ = cos θ` and `(Q û₁)·û₂ = cos θ cos α + sin θ sin α` (the sense: from `u₁` toward `u₂`).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R574, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 2 (PLACE); placed from `patterns_codex2\prove_row50\Row50Angle.lean` line 1139; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 971781f33057b409...). Class: CHECK-FREEZE-5: G3, G4: general in its class, no place singled out (the gate's check B re-read on the text). -/
theorem turn_angle_every_direction (κ : ℝ) (hκ : 0 < κ) (u₁ u₂ : E)
    (h₁ : κ * ‖u₁‖ ^ 2 < 1) (h₂ : κ * ‖u₂‖ ^ 2 < 1) (hind : LinearIndependent ℝ ![u₁, u₂])
    (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : alongLine κ u₂ ∘ₗ alongLine κ u₁ = turnOf Q ∘ₗ alongLine κ (addVel κ u₁ u₂)) :
    (0 < InnerProductGeometry.angle u₁ u₂ ∧ InnerProductGeometry.angle u₁ u₂ < Real.pi) ∧
    (∃! θ : ℝ, 0 ≤ θ ∧ θ < Real.pi ∧
      Real.tan (θ / 2) =
        (Real.sqrt κ * gam κ ‖u₁‖ * ‖u₁‖ / (1 + gam κ ‖u₁‖)) *
          (Real.sqrt κ * gam κ ‖u₂‖ * ‖u₂‖ / (1 + gam κ ‖u₂‖)) *
            Real.sin (InnerProductGeometry.angle u₁ u₂) /
        (1 + (Real.sqrt κ * gam κ ‖u₁‖ * ‖u₁‖ / (1 + gam κ ‖u₁‖)) *
          (Real.sqrt κ * gam κ ‖u₂‖ * ‖u₂‖ / (1 + gam κ ‖u₂‖)) *
            Real.cos (InnerProductGeometry.angle u₁ u₂))) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ < Real.pi →
      Real.tan (θ / 2) =
        (Real.sqrt κ * gam κ ‖u₁‖ * ‖u₁‖ / (1 + gam κ ‖u₁‖)) *
          (Real.sqrt κ * gam κ ‖u₂‖ * ‖u₂‖ / (1 + gam κ ‖u₂‖)) *
            Real.sin (InnerProductGeometry.angle u₁ u₂) /
        (1 + (Real.sqrt κ * gam κ ‖u₁‖ * ‖u₁‖ / (1 + gam κ ‖u₁‖)) *
          (Real.sqrt κ * gam κ ‖u₂‖ * ‖u₂‖ / (1 + gam κ ‖u₂‖)) *
            Real.cos (InnerProductGeometry.angle u₁ u₂)) →
      inner ℝ (Q (‖u₁‖⁻¹ • u₁)) (‖u₁‖⁻¹ • u₁) = Real.cos θ ∧
      inner ℝ (Q (‖u₁‖⁻¹ • u₁)) (‖u₂‖⁻¹ • u₂) =
        Real.cos θ * Real.cos (InnerProductGeometry.angle u₁ u₂) +
          Real.sin θ * Real.sin (InnerProductGeometry.angle u₁ u₂)) := by
  have hκ0 : 0 ≤ κ := hκ.le
  have hu₁ : u₁ ≠ 0 := by simpa using hind.ne_zero 0
  have hu₂ : u₂ ≠ 0 := by simpa using hind.ne_zero 1
  have hnp : ∀ r : ℝ, u₂ ≠ r • u₁ := by
    intro r hr
    have h0 := LinearIndependent.pair_iff.mp hind r (-1) (by rw [hr]; module)
    norm_num at h0
  have hα0 : InnerProductGeometry.angle u₁ u₂ ≠ 0 := by
    intro h
    obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h
    exact hnp r hr
  have hαπ : InnerProductGeometry.angle u₁ u₂ ≠ Real.pi := by
    intro h
    obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
    exact hnp r hr
  have hαpos : 0 < InnerProductGeometry.angle u₁ u₂ :=
    lt_of_le_of_ne (InnerProductGeometry.angle_nonneg u₁ u₂) (Ne.symm hα0)
  have hαlt : InnerProductGeometry.angle u₁ u₂ < Real.pi :=
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi u₁ u₂) hαπ
  refine ⟨⟨hαpos, hαlt⟩, ?_⟩
  -- the scalars
  have hQu := turn_on_first hκ h₁ h₂ hQ
  have hg₁ := gam_pos h₁
  have hg₂ := gam_pos h₂
  have hsq₁ := gam_sq h₁
  have hsq₂ := gam_sq h₂
  have hd := one_add_pos hκ0 h₁ h₂
  have hν₁ : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁
  have hν₂ : 0 < ‖u₂‖ := norm_pos_iff.mpr hu₂
  have hn₁ : ‖u₁‖ ^ 2 = (gam κ ‖u₁‖ ^ 2 - 1) / (κ * gam κ ‖u₁‖ ^ 2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-1 : ℝ) * hsq₁
  have hn₂ : ‖u₂‖ ^ 2 = (gam κ ‖u₂‖ ^ 2 - 1) / (κ * gam κ ‖u₂‖ ^ 2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-1 : ℝ) * hsq₂
  have hcos : Real.cos (InnerProductGeometry.angle u₁ u₂) * (‖u₁‖ * ‖u₂‖) = inner ℝ u₁ u₂ := by
    rw [InnerProductGeometry.cos_angle, div_mul_cancel₀ _ (by positivity)]
  have hsin : Real.sin (InnerProductGeometry.angle u₁ u₂) ^ 2 =
      1 - Real.cos (InnerProductGeometry.angle u₁ u₂) ^ 2 := Real.sin_sq _
  have hsin0 : 0 ≤ Real.sin (InnerProductGeometry.angle u₁ u₂) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg u₁ u₂)
      (InnerProductGeometry.angle_le_pi u₁ u₂)
  have hDe : (1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) +
      κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂ =
      1 + gam κ ‖u₁‖ + gam κ ‖u₂‖ + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) := by ring
  have hD : 0 < (1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) +
      κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂ := by
    rw [hDe]
    positivity
  have hD0 := hD.ne'
  have hs : 0 < 1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) := by positivity
  have hk : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ0
  -- τ₁τ₂ and the half-angle's tangent X
  have hT : (Real.sqrt κ * gam κ ‖u₁‖ * ‖u₁‖ / (1 + gam κ ‖u₁‖)) *
      (Real.sqrt κ * gam κ ‖u₂‖ * ‖u₂‖ / (1 + gam κ ‖u₂‖)) =
      κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * (‖u₁‖ * ‖u₂‖) /
        ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖)) := by
    rw [div_mul_div_comm]
    congr 1
    linear_combination (gam κ ‖u₁‖ * gam κ ‖u₂‖ * ‖u₁‖ * ‖u₂‖) * hk
  rw [hT]
  set α := InnerProductGeometry.angle u₁ u₂ with hα
  set X := κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * (‖u₁‖ * ‖u₂‖) /
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖)) * Real.sin α /
    (1 + κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * (‖u₁‖ * ‖u₂‖) /
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖)) * Real.cos α) with hXdef
  have h1 : 1 + gam κ ‖u₁‖ ≠ 0 := by positivity
  have h2 : 1 + gam κ ‖u₂‖ ≠ 0 := by positivity
  have hden : 1 + κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * (‖u₁‖ * ‖u₂‖) /
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖)) * Real.cos α =
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) + κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂) /
        ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖)) := by
    rw [← hcos]
    field_simp
  have hXc : X = κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * (‖u₁‖ * ‖u₂‖) * Real.sin α /
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) + κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂) := by
    rw [hXdef, hden]
    field_simp
  have hX0 : 0 ≤ X := by
    rw [hXc]
    exact div_nonneg (mul_nonneg (by positivity) hsin0) hD.le
  have hr : (‖u₁‖ * ‖u₂‖) ^ 2 * (1 - Real.cos α ^ 2) =
      ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - inner ℝ u₁ u₂ ^ 2 := by
    rw [← hcos]
    ring
  have hX2 : X ^ 2 = κ ^ 2 * gam κ ‖u₁‖ ^ 2 * gam κ ‖u₂‖ ^ 2 *
      (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - inner ℝ u₁ u₂ ^ 2) /
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) + κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂) ^ 2 := by
    rw [hXc, div_pow]
    congr 1
    rw [show (κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * (‖u₁‖ * ‖u₂‖) * Real.sin α) ^ 2 =
        κ ^ 2 * gam κ ‖u₁‖ ^ 2 * gam κ ‖u₂‖ ^ 2 * ((‖u₁‖ * ‖u₂‖) ^ 2 * Real.sin α ^ 2) by ring,
      hsin, hr]
  have hXs : X * Real.sin α * (‖u₁‖ * ‖u₂‖) = κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ *
      (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - inner ℝ u₁ u₂ ^ 2) /
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) + κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂) := by
    rw [hXc, div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    rw [show κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * (‖u₁‖ * ‖u₂‖) * Real.sin α * Real.sin α *
        (‖u₁‖ * ‖u₂‖) =
        κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * ((‖u₁‖ * ‖u₂‖) ^ 2 * Real.sin α ^ 2) by ring, hsin, hr]
  -- 1 + X² in closed form
  have hpoly : ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) +
      κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂) ^ 2 +
      κ ^ 2 * gam κ ‖u₁‖ ^ 2 * gam κ ‖u₂‖ ^ 2 * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - inner ℝ u₁ u₂ ^ 2) =
      2 * (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) *
        ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖)) := by
    rw [hn₁, hn₂]
    have hκ' : κ ≠ 0 := hκ.ne'
    have hg₁' : gam κ ‖u₁‖ ≠ 0 := hg₁.ne'
    have hg₂' : gam κ ‖u₂‖ ≠ 0 := hg₂.ne'
    field_simp
    ring
  have h1X : 1 + X ^ 2 = 2 * (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) *
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖)) /
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) +
        κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂) ^ 2 := by
    rw [hX2, ← hpoly, eq_div_iff (pow_ne_zero 2 hD.ne'), add_mul, one_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')]
  -- (b): exactly one θ ∈ [0, π) with tan(θ/2) = X
  refine ⟨⟨2 * Real.arctan X, ⟨?_, ?_, ?_⟩, fun θ hθ => ?_⟩, ?_⟩
  · have := Real.arctan_nonneg.mpr hX0
    linarith
  · have := Real.arctan_lt_pi_div_two X
    linarith
  · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  · obtain ⟨hθ0, hθπ, htan⟩ := hθ
    have h := Real.arctan_tan (x := θ / 2) (by linarith [Real.pi_pos]) (by linarith)
    rw [htan] at h
    linarith
  -- (c): the two equations
  intro θ hθ0 hθπ htan
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsθ : Real.sin (θ / 2) = X * Real.cos (θ / 2) := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']
  have hC : Real.cos (θ / 2) ^ 2 * (1 + X ^ 2) = 1 := by
    have := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hsθ] at this
    linear_combination this
  have h2θ : 2 * (θ / 2) = θ := by ring
  have hcosθ : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [h2θ] at h
    exact h
  have hsinθ : Real.sin θ = 2 * X * Real.cos (θ / 2) ^ 2 := by
    have h := Real.sin_two_mul (θ / 2)
    rw [h2θ, hsθ] at h
    linear_combination h
  have h1X0 : 1 + X ^ 2 ≠ 0 := by positivity
  have hCc : Real.cos (θ / 2) ^ 2 =
      ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖) +
        κ * gam κ ‖u₁‖ * gam κ ‖u₂‖ * inner ℝ u₁ u₂) ^ 2 /
      (2 * (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) *
        ((1 + gam κ ‖u₁‖) * (1 + gam κ ‖u₂‖))) := by
    have e : Real.cos (θ / 2) ^ 2 = 1 / (1 + X ^ 2) := by
      rw [eq_div_iff h1X0]
      exact hC
    rw [e, h1X, one_div_div]
  -- Q û₁ against û₁ and û₂
  have hin1 : inner ℝ (Q (‖u₁‖⁻¹ • u₁)) (‖u₁‖⁻¹ • u₁) =
      ‖u₁‖⁻¹ * ‖u₁‖⁻¹ * ((gam κ ‖u₁‖ + gam κ ‖u₂‖) /
        (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) * ‖u₁‖ ^ 2 +
      gam κ ‖u₂‖ * (gam κ ‖u₁‖ - 1) *
          (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) + gam κ ‖u₁‖ + gam κ ‖u₂‖) /
        (gam κ ‖u₁‖ * (1 + gam κ ‖u₂‖) *
          (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂))) * inner ℝ u₁ u₂) := by
    rw [map_smul, hQu]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm u₁ u₂]
    ring
  have hin2 : inner ℝ (Q (‖u₁‖⁻¹ • u₁)) (‖u₂‖⁻¹ • u₂) =
      ‖u₁‖⁻¹ * ‖u₂‖⁻¹ * ((gam κ ‖u₁‖ + gam κ ‖u₂‖) /
        (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂)) * inner ℝ u₁ u₂ +
      gam κ ‖u₂‖ * (gam κ ‖u₁‖ - 1) *
          (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) + gam κ ‖u₁‖ + gam κ ‖u₂‖) /
        (gam κ ‖u₁‖ * (1 + gam κ ‖u₂‖) *
          (1 + gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂))) * ‖u₂‖ ^ 2) := by
    rw [map_smul, hQu]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
      real_inner_self_eq_norm_sq]
    ring
  have hκ' : κ ≠ 0 := hκ.ne'
  have hg₁' : gam κ ‖u₁‖ ≠ 0 := hg₁.ne'
  have hg₂' : gam κ ‖u₂‖ ≠ 0 := hg₂.ne'
  have hν₁' : ‖u₁‖ ≠ 0 := hν₁.ne'
  have hν₂' : ‖u₂‖ ≠ 0 := hν₂.ne'
  refine ⟨?_, ?_⟩
  · -- (Q û₁)·û₁ = cos θ
    rw [hin1, hcosθ, hCc]
    have e : ‖u₁‖⁻¹ * ‖u₁‖⁻¹ = (‖u₁‖ ^ 2)⁻¹ := by
      rw [← mul_inv, sq]
    rw [e, inv_mul_eq_div, div_eq_iff (pow_ne_zero 2 hν₁')]
    rw [hn₁]
    have hD' := hD.ne'
    have hs' := hs.ne'
    generalize gam κ ‖u₁‖ = g₁ at *
    generalize gam κ ‖u₂‖ = g₂ at *
    generalize inner ℝ u₁ u₂ = d at *
    field_simp
    ring
  · -- (Q û₁)·û₂ = cos θ cos α + sin θ sin α: the sense, from u₁ toward u₂
    rw [hin2, hcosθ, hsinθ]
    have e : ‖u₁‖⁻¹ * ‖u₂‖⁻¹ = (‖u₁‖ * ‖u₂‖)⁻¹ := by
      rw [mul_inv]
    have e2 : (2 * Real.cos (θ / 2) ^ 2 - 1) * Real.cos α +
        2 * X * Real.cos (θ / 2) ^ 2 * Real.sin α =
        ((2 * Real.cos (θ / 2) ^ 2 - 1) * (Real.cos α * (‖u₁‖ * ‖u₂‖)) +
          2 * Real.cos (θ / 2) ^ 2 * (X * Real.sin α * (‖u₁‖ * ‖u₂‖))) /
          (‖u₁‖ * ‖u₂‖) := by
      field_simp
    rw [e, e2, hcos, hXs, hCc, inv_mul_eq_div]
    congr 1
    rw [hn₁, hn₂]
    have hD' := hD.ne'
    have hs' := hs.ne'
    generalize gam κ ‖u₁‖ = g₁ at *
    generalize gam κ ‖u₂‖ = g₂ at *
    generalize inner ℝ u₁ u₂ = d at *
    field_simp
    ring


/-- The guard of R574 (not true by empty hypotheses): in every finite-dimensional real
inner-product space that holds two linearly independent vectors `v₁`, `v₂`, and for every `κ > 0`,
the hypotheses of `turn_angle_every_direction` hold together: `uᵢ = (1 + κ|vᵢ|²)⁻¹ vᵢ` are below
the ceiling and independent, and (iv)'s turn `Q` exists (`two_changes`). -/
theorem turn_angle_hypotheses_met [FiniteDimensional ℝ E] (κ : ℝ) (hκ : 0 < κ) (v₁ v₂ : E)
    (hv : LinearIndependent ℝ ![v₁, v₂]) :
    ∃ u₁ u₂ : E, κ * ‖u₁‖ ^ 2 < 1 ∧ κ * ‖u₂‖ ^ 2 < 1 ∧ LinearIndependent ℝ ![u₁, u₂] ∧
      ∃ Q : E ≃ₗᵢ[ℝ] E,
        alongLine κ u₂ ∘ₗ alongLine κ u₁ = turnOf Q ∘ₗ alongLine κ (addVel κ u₁ u₂) := by
  have hsmall : ∀ v : E, κ * ‖(1 + κ * ‖v‖ ^ 2)⁻¹ • v‖ ^ 2 < 1 := by
    intro v
    have hx : 0 ≤ κ * ‖v‖ ^ 2 := by positivity
    have hpos : 0 < 1 + κ * ‖v‖ ^ 2 := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow, inv_pow,
      inv_mul_eq_div, ← mul_div_assoc, div_lt_one (by positivity)]
    nlinarith
  refine ⟨(1 + κ * ‖v₁‖ ^ 2)⁻¹ • v₁, (1 + κ * ‖v₂‖ ^ 2)⁻¹ • v₂, hsmall v₁, hsmall v₂, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff] at hv ⊢
    intro s t hst
    have hp₁ : (1 + κ * ‖v₁‖ ^ 2)⁻¹ ≠ 0 := by positivity
    have hp₂ : (1 + κ * ‖v₂‖ ^ 2)⁻¹ ≠ 0 := by positivity
    obtain ⟨h1, h2⟩ := hv (s * (1 + κ * ‖v₁‖ ^ 2)⁻¹) (t * (1 + κ * ‖v₂‖ ^ 2)⁻¹)
      (by rw [← smul_smul, ← smul_smul]; exact hst)
    exact ⟨(mul_eq_zero.mp h1).resolve_right hp₁, (mul_eq_zero.mp h2).resolve_right hp₂⟩
  · obtain ⟨-, Q, hQ⟩ := two_changes hκ.le (hsmall v₁) (hsmall v₂)
    exact ⟨Q, hQ⟩


/-! ## Row 50 (register row R573): C4, with (iv) as correction 10 freezes it -/

/-- **C4** (DERIVE-HAND-C4 section 8, with (iv) as correction 10 freezes it). For every finite
number of distance coordinates and every κ ≥ 0: (i) every change is one change along one line
followed by a turn, both unique; (ii) every change keeps t² − κ|x|² and the direction of time;
(iii) the change along every line is a change of frame; (iv) two changes along any two lines are
the change along the composed velocity, below the ceiling, with γ(w) = γ₁γ₂(1 + κu₁·u₂), followed
by a turn Q that is the identity off the plane of u₁ and u₂ and has determinant one, and for κ > 0
Q is the identity exactly when the two lines agree; (v) for κ > 0 the changes are exactly the
linear maps that keep t² − κ|x|² and the direction of time.

Hypotheses and labels (FROZEN.json row 50, `premises`): `hSR1` (SR1-LINE, FOLLOWS in SR-1); `hκ` (K0, K+, FOLLOWS); `hturn` (S-I with E-R, L-4); `hcomp` (A-2 with COMP, L-3); `hrest` (A-1e) and `hvel` (L-1e): UNTRACED readings of the anchor's words, which carry the converse (`rest_vel_of_inside` above; `rest_vel_iff_inside`); (v) uses SA-2's linearity. Theorem 2 (f), the other order, is not in this row (PROVE-ROW-50 section 7).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R573, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 3 (PLACE); placed from `patterns_codex2\prove_row50\Row50Angle.lean` line 795 (the proof CHECK-PROVE-ROW-50 passed; the plan's column names `check_derive_hand_c4_scripts\C4Proofs.lean`, whose statement lacks correction 10's three conjuncts and differs from the frozen text); the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 5acca021e7b2d198...). Class: GENERAL (every finite-dimensional real inner-product space, every κ ≥ 0; κ > 0 for (iv)'s iff and for (v)). -/
theorem change_of_frame_every_direction [FiniteDimensional ℝ E] (κ : ℝ) (hκ : 0 ≤ κ)
    (𝒞 : Set (ℝ × E →ₗ[ℝ] ℝ × E)) (e : E) (he : ‖e‖ = 1)
    (hSR1 : ∀ v : ℝ, κ * v ^ 2 < 1 → alongLine κ (v • e) ∈ 𝒞)
    (hturn : ∀ Q : E ≃ₗᵢ[ℝ] E, turnOf Q ∈ 𝒞)
    (hcomp : ∀ c₁ ∈ 𝒞, ∀ c₂ ∈ 𝒞, c₂ ∘ₗ c₁ ∈ 𝒞)
    (hrest : ∀ c ∈ 𝒞, (∃ a : ℝ, c (1, 0) = (a, 0)) → ∃ Q : E ≃ₗᵢ[ℝ] E, c = turnOf Q)
    (hvel : ∀ c ∈ 𝒞, ∃ w : E, κ * ‖w‖ ^ 2 < 1 ∧ ∃ a : ℝ, 0 < a ∧ c (a, a • w) = (1, 0)) :
    (∀ c ∈ 𝒞, ∃ w : E, κ * ‖w‖ ^ 2 < 1 ∧ ∃ Q : E ≃ₗᵢ[ℝ] E,
        c = turnOf Q ∘ₗ alongLine κ w ∧
        ∀ (w' : E) (Q' : E ≃ₗᵢ[ℝ] E), κ * ‖w'‖ ^ 2 < 1 → c = turnOf Q' ∘ₗ alongLine κ w' →
          w' = w ∧ Q' = Q) ∧
    (∀ c ∈ 𝒞, (∀ X, formK κ (c X) = formK κ X) ∧ 0 < (c (1, 0)).1) ∧
    (∀ u : E, κ * ‖u‖ ^ 2 < 1 → alongLine κ u ∈ 𝒞) ∧
    (∀ u₁ u₂ : E, κ * ‖u₁‖ ^ 2 < 1 → κ * ‖u₂‖ ^ 2 < 1 →
      κ * ‖addVel κ u₁ u₂‖ ^ 2 < 1 ∧
      ∃ Q : E ≃ₗᵢ[ℝ] E,
        alongLine κ u₂ ∘ₗ alongLine κ u₁ = turnOf Q ∘ₗ alongLine κ (addVel κ u₁ u₂) ∧
        gam κ ‖addVel κ u₁ u₂‖ = gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) ∧
        (∀ z, inner ℝ u₁ z = 0 → inner ℝ u₂ z = 0 → Q z = z) ∧
        LinearMap.det Q.toLinearMap = 1 ∧
        (0 < κ → (Q = LinearIsometryEquiv.refl ℝ E ↔ ∃ r : ℝ, u₂ = r • u₁ ∨ u₁ = r • u₂))) ∧
    (0 < κ → ∀ c : ℝ × E →ₗ[ℝ] ℝ × E,
      c ∈ 𝒞 ↔ ((∀ X, formK κ (c X) = formK κ X) ∧ 0 < (c (1, 0)).1)) := by
  have hiii := every_line_in 𝒞 he hSR1 hturn hcomp
  -- cancelling a change along a line on the right
  have cancel : ∀ {w : E}, κ * ‖w‖ ^ 2 < 1 → ∀ {Q Q' : E ≃ₗᵢ[ℝ] E},
      turnOf Q' ∘ₗ alongLine κ w = turnOf Q ∘ₗ alongLine κ w → Q' = Q := by
    intro w hw Q Q' h3
    apply turnOf_injective_param
    calc turnOf Q' = (turnOf Q' ∘ₗ alongLine κ w) ∘ₗ alongLine κ (-w) := by
          rw [LinearMap.comp_assoc, alongLine_comp_neg hw, LinearMap.comp_id]
      _ = (turnOf Q ∘ₗ alongLine κ w) ∘ₗ alongLine κ (-w) := by rw [h3]
      _ = turnOf Q := by rw [LinearMap.comp_assoc, alongLine_comp_neg hw, LinearMap.comp_id]
  -- (i)
  have hi : ∀ c ∈ 𝒞, ∃ w : E, κ * ‖w‖ ^ 2 < 1 ∧ ∃ Q : E ≃ₗᵢ[ℝ] E,
      c = turnOf Q ∘ₗ alongLine κ w ∧
      ∀ (w' : E) (Q' : E ≃ₗᵢ[ℝ] E), κ * ‖w'‖ ^ 2 < 1 → c = turnOf Q' ∘ₗ alongLine κ w' →
        w' = w ∧ Q' = Q := by
    intro c hc
    obtain ⟨w, hw, a, ha, hca⟩ := hvel c hc
    have hwneg : κ * ‖-w‖ ^ 2 < 1 := by rwa [norm_neg]
    have hd : c ∘ₗ alongLine κ (-w) ∈ 𝒞 := hcomp _ (hiii _ hwneg) _ hc
    have hd1 : ∃ a' : ℝ, (c ∘ₗ alongLine κ (-w)) (1, 0) = (a', 0) := by
      refine ⟨gam κ ‖w‖ / a, ?_⟩
      have hpt : ((gam κ ‖w‖, gam κ ‖w‖ • w) : ℝ × E) = (gam κ ‖w‖ / a) • ((a, a • w) : ℝ × E) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, smul_eq_mul]
          field_simp
        · simp only [Prod.smul_snd, smul_smul]
          congr 1
          field_simp
      rw [LinearMap.comp_apply, alongLine_neg_one, hpt, map_smul, hca]
      simp
    obtain ⟨Q, hQ⟩ := hrest _ hd hd1
    have hcQ : c = turnOf Q ∘ₗ alongLine κ w := by
      calc c = c ∘ₗ (alongLine κ (-w) ∘ₗ alongLine κ w) := by
            rw [alongLine_neg_comp hw, LinearMap.comp_id]
        _ = (c ∘ₗ alongLine κ (-w)) ∘ₗ alongLine κ w := by rw [LinearMap.comp_assoc]
        _ = turnOf Q ∘ₗ alongLine κ w := by rw [hQ]
    refine ⟨w, hw, Q, hcQ, ?_⟩
    intro w' Q' hw' hc'
    have e1 : c (gam κ ‖w'‖, gam κ ‖w'‖ • w') = (1, 0) := by
      rw [hc', LinearMap.comp_apply, alongLine_gam_point hw', turnOf_one]
    have e2 : c (gam κ ‖w‖, gam κ ‖w‖ • w) = (1, 0) := by
      rw [hcQ, LinearMap.comp_apply, alongLine_gam_point hw, turnOf_one]
    have key : ∀ Z, alongLine κ (-w) (turnOf Q.symm (c Z)) = Z := by
      intro Z
      rw [hcQ, LinearMap.comp_apply]
      have h5 : turnOf Q.symm (turnOf Q (alongLine κ w Z)) = alongLine κ w Z := by
        simp [turnOf_apply]
      rw [h5, ← LinearMap.comp_apply (alongLine κ (-w)), alongLine_neg_comp hw,
        LinearMap.id_apply]
    have hinj : Function.Injective c := by
      intro X Y hXY
      rw [← key X, ← key Y, hXY]
    have hpt := hinj (e1.trans e2.symm)
    have hg : gam κ ‖w'‖ = gam κ ‖w‖ := congrArg Prod.fst hpt
    have hww : w' = w := by
      have h2 := congrArg Prod.snd hpt
      simp only at h2
      rw [hg] at h2
      exact smul_right_injective E (gam_pos hw).ne' h2
    subst hww
    exact ⟨rfl, cancel hw (hc'.symm.trans hcQ)⟩
  -- (ii)
  have hii : ∀ c ∈ 𝒞, (∀ X, formK κ (c X) = formK κ X) ∧ 0 < (c (1, 0)).1 := by
    intro c hc
    obtain ⟨w, hw, Q, hcQ, -⟩ := hi c hc
    refine ⟨fun X => ?_, ?_⟩
    · rw [hcQ, LinearMap.comp_apply, turnOf_formK, alongLine_formK hw]
    · rw [hcQ, LinearMap.comp_apply, alongLine_one, turnOf_apply]
      exact gam_pos hw
  -- (iv), with correction 10's three conjuncts
  have hiv : ∀ u₁ u₂ : E, κ * ‖u₁‖ ^ 2 < 1 → κ * ‖u₂‖ ^ 2 < 1 →
      κ * ‖addVel κ u₁ u₂‖ ^ 2 < 1 ∧
      ∃ Q : E ≃ₗᵢ[ℝ] E,
        alongLine κ u₂ ∘ₗ alongLine κ u₁ = turnOf Q ∘ₗ alongLine κ (addVel κ u₁ u₂) ∧
        gam κ ‖addVel κ u₁ u₂‖ = gam κ ‖u₁‖ * gam κ ‖u₂‖ * (1 + κ * inner ℝ u₁ u₂) ∧
        (∀ z, inner ℝ u₁ z = 0 → inner ℝ u₂ z = 0 → Q z = z) ∧
        LinearMap.det Q.toLinearMap = 1 ∧
        (0 < κ → (Q = LinearIsometryEquiv.refl ℝ E ↔ ∃ r : ℝ, u₂ = r • u₁ ∨ u₁ = r • u₂)) := by
    intro u₁ u₂ h₁ h₂
    obtain ⟨hlt, hg⟩ := addVel_inside_gam hκ h₁ h₂
    obtain ⟨-, Q, hQ⟩ := two_changes hκ h₁ h₂
    refine ⟨hlt, Q, hQ, hg, fun z hz₁ hz₂ => ?_, ?_,
      fun hpos => ⟨fun hQr => ?_, fun hdep => ?_⟩⟩
    · -- the plane: every z orthogonal to u₁ and u₂ is kept
      have h := congrArg (fun c : ℝ × E →ₗ[ℝ] ℝ × E => (c (0, z)).2) hQ
      simp only [LinearMap.comp_apply, alongLine_perp κ hz₁, alongLine_perp κ hz₂,
        alongLine_perp κ (addVel_perp κ hz₁ hz₂), turnOf_apply] at h
      exact h.symm
    · -- det Q = 1: every change along a line has determinant one
      have h : LinearMap.det (alongLine κ u₂ ∘ₗ alongLine κ u₁) =
          LinearMap.det (turnOf Q ∘ₗ alongLine κ (addVel κ u₁ u₂)) := by rw [hQ]
      rw [LinearMap.det_comp, LinearMap.det_comp, det_alongLine h₁, det_alongLine h₂,
        det_alongLine hlt, det_turnOf] at h
      linarith
    · have hL : alongLine κ u₂ ∘ₗ alongLine κ u₁ = alongLine κ (addVel κ u₁ u₂) := by
        rw [hQ, hQr, turnOf_refl, LinearMap.id_comp]
      exact no_turn_dep hpos h₁ h₂ hL
    · have hL := dep_comp hκ h₁ h₂ hdep
      apply cancel hlt
      rw [← hQ, turnOf_refl, LinearMap.id_comp, hL]
  -- (v)
  have hv : 0 < κ → ∀ c : ℝ × E →ₗ[ℝ] ℝ × E,
      c ∈ 𝒞 ↔ ((∀ X, formK κ (c X) = formK κ X) ∧ 0 < (c (1, 0)).1) := by
    intro hpos c
    refine ⟨hii c, fun ⟨hk, ht⟩ => ?_⟩
    obtain ⟨w, hw, Q, hcQ⟩ := polar hpos hk ht
    rw [hcQ]
    exact hcomp _ (hiii w hw) _ (hturn Q)
  exact ⟨hi, hii, hiii, hiv, hv⟩

/-- The checker's addition: the guard for EVERY `κ ≥ 0` (`κ = 0` included), with `𝒞` the set of
turns after changes along lines. The proposed guard covers `κ > 0` only, and at `κ = 0` its set of
form keepers does not meet `hrest`.

Holder: this module, beside row 50, which it guards (REV-LEAN-5G, decision item 3). The copy placed earlier in the patterns root (`Patterns/Round2/AttrHandedness.lean`, LEAN-WRITER-2) guards a statement that root does not hold; it is a duplicate across the two roots. -/
theorem c4_hypotheses_met_every_kappa [FiniteDimensional ℝ E] (κ : ℝ) (hκ : 0 ≤ κ) (e : E)
    (he : ‖e‖ = 1) :
    let 𝒞 : Set (ℝ × E →ₗ[ℝ] ℝ × E) :=
      {c | ∃ w : E, κ * ‖w‖ ^ 2 < 1 ∧ ∃ Q : E ≃ₗᵢ[ℝ] E, c = turnOf Q ∘ₗ alongLine κ w}
    (∀ v : ℝ, κ * v ^ 2 < 1 → alongLine κ (v • e) ∈ 𝒞) ∧
    (∀ Q : E ≃ₗᵢ[ℝ] E, turnOf Q ∈ 𝒞) ∧
    (∀ c₁ ∈ 𝒞, ∀ c₂ ∈ 𝒞, c₂ ∘ₗ c₁ ∈ 𝒞) ∧
    (∀ c ∈ 𝒞, (∃ a : ℝ, c (1, 0) = (a, 0)) → ∃ Q : E ≃ₗᵢ[ℝ] E, c = turnOf Q) ∧
    (∀ c ∈ 𝒞, ∃ w : E, κ * ‖w‖ ^ 2 < 1 ∧ ∃ a : ℝ, 0 < a ∧ c (a, a • w) = (1, 0)) := by
  intro 𝒞
  obtain ⟨hrest, hvel⟩ := rest_vel_of_inside (κ := κ) 𝒞 (fun c hc => hc)
  refine ⟨fun v hv => ?_, fun Q => ?_, ?_, hrest, hvel⟩
  · refine ⟨v • e, ?_, LinearIsometryEquiv.refl ℝ E, ?_⟩
    · rwa [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    · rw [turnOf_refl, LinearMap.id_comp]
  · exact ⟨0, by simp, Q, by rw [alongLine_zero, LinearMap.comp_id]⟩
  · rintro c₁ ⟨w₁, hw₁, Q₁, rfl⟩ c₂ ⟨w₂, hw₂, Q₂, rfl⟩
    have hw₂' : κ * ‖Q₁.symm w₂‖ ^ 2 < 1 := by rwa [LinearIsometryEquiv.norm_map]
    obtain ⟨hlt, Q', hQ'⟩ := two_changes hκ hw₁ hw₂'
    refine ⟨addVel κ w₁ (Q₁.symm w₂), hlt, Q'.trans (Q₁.trans Q₂), ?_⟩
    have hconj : alongLine κ w₂ ∘ₗ turnOf Q₁ = turnOf Q₁ ∘ₗ alongLine κ (Q₁.symm w₂) := by
      have h := turn_conj κ Q₁ (Q₁.symm w₂)
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      rw [← h]
      refine LinearMap.ext fun X => ?_
      simp [turnOf_apply]
    calc (turnOf Q₂ ∘ₗ alongLine κ w₂) ∘ₗ (turnOf Q₁ ∘ₗ alongLine κ w₁)
        = turnOf Q₂ ∘ₗ ((alongLine κ w₂ ∘ₗ turnOf Q₁) ∘ₗ alongLine κ w₁) := by
          simp only [LinearMap.comp_assoc]
      _ = turnOf Q₂ ∘ₗ (turnOf Q₁ ∘ₗ (alongLine κ (Q₁.symm w₂) ∘ₗ alongLine κ w₁)) := by
          rw [hconj, LinearMap.comp_assoc]
      _ = turnOf Q₂ ∘ₗ (turnOf Q₁ ∘ₗ (turnOf Q' ∘ₗ alongLine κ (addVel κ w₁ (Q₁.symm w₂)))) := by
          rw [hQ']
      _ = turnOf (Q'.trans (Q₁.trans Q₂)) ∘ₗ alongLine κ (addVel κ w₁ (Q₁.symm w₂)) := by
          rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, turnOf_comp, turnOf_comp]

end General

end Proofs.General.ChangeOfFrame

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.ChangeOfFrame.alongLine_apply
#print axioms Proofs.General.ChangeOfFrame.turnOf_apply
#print axioms Proofs.General.ChangeOfFrame.gfacts
#print axioms Proofs.General.ChangeOfFrame.gam_zero_kappa
#print axioms Proofs.General.ChangeOfFrame.alongLine_neg_comp
#print axioms Proofs.General.ChangeOfFrame.alongLine_formK
#print axioms Proofs.General.ChangeOfFrame.alongLine_one
#print axioms Proofs.General.ChangeOfFrame.alongLine_neg_one
#print axioms Proofs.General.ChangeOfFrame.alongLine_gam_point
#print axioms Proofs.General.ChangeOfFrame.turnOf_formK
#print axioms Proofs.General.ChangeOfFrame.turnOf_one
#print axioms Proofs.General.ChangeOfFrame.turnOf_refl
#print axioms Proofs.General.ChangeOfFrame.turnOf_comp_symm
#print axioms Proofs.General.ChangeOfFrame.turnOf_injective_param
#print axioms Proofs.General.ChangeOfFrame.turn_conj
#print axioms Proofs.General.ChangeOfFrame.exists_turn_to
#print axioms Proofs.General.ChangeOfFrame.gam_norm_smul_unit
#print axioms Proofs.General.ChangeOfFrame.alongLine_zero
#print axioms Proofs.General.ChangeOfFrame.every_line_in
#print axioms Proofs.General.ChangeOfFrame.alongLine_comp_neg
#print axioms Proofs.General.ChangeOfFrame.formK_add
#print axioms Proofs.General.ChangeOfFrame.keeps_bilin
#print axioms Proofs.General.ChangeOfFrame.fix_time
#print axioms Proofs.General.ChangeOfFrame.polar_at
#print axioms Proofs.General.ChangeOfFrame.polar
#print axioms Proofs.General.ChangeOfFrame.one_add_pos
#print axioms Proofs.General.ChangeOfFrame.comp_preimage
#print axioms Proofs.General.ChangeOfFrame.alongLine_line
#print axioms Proofs.General.ChangeOfFrame.addVel_line
#print axioms Proofs.General.ChangeOfFrame.dep_comp
#print axioms Proofs.General.ChangeOfFrame.no_turn_dep
#print axioms Proofs.General.ChangeOfFrame.rest_vel_of_inside
#print axioms Proofs.General.ChangeOfFrame.turnOf_comp
#print axioms Proofs.General.ChangeOfFrame.two_changes
#print axioms Proofs.General.ChangeOfFrame.addVel_inside_gam
#print axioms Proofs.General.ChangeOfFrame.alongLine_perp
#print axioms Proofs.General.ChangeOfFrame.addVel_perp
#print axioms Proofs.General.ChangeOfFrame.det_turnOf
#print axioms Proofs.General.ChangeOfFrame.det_alongLine
#print axioms Proofs.General.ChangeOfFrame.alongLine_plane₁
#print axioms Proofs.General.ChangeOfFrame.alongLine_plane₂
#print axioms Proofs.General.ChangeOfFrame.alongLine_plane_neg
#print axioms Proofs.General.ChangeOfFrame.addVel_plane
#print axioms Proofs.General.ChangeOfFrame.turn_on_first
#print axioms Proofs.General.ChangeOfFrame.turn_angle_every_direction
#print axioms Proofs.General.ChangeOfFrame.turn_angle_hypotheses_met
#print axioms Proofs.General.ChangeOfFrame.change_of_frame_every_direction
#print axioms Proofs.General.ChangeOfFrame.c4_hypotheses_met_every_kappa
