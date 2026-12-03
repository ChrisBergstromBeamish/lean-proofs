import Mathlib

/-!
# PROOF-2 · Basic: the setting, the function of the frame, and what the count requires

Module `Proofs.HiddenStaticConstant.Basic` (PROOF-2, piece 1).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. It imports
Mathlib only. Its last section prints the axioms of every theorem.

## Contents

* D1–D12: the definitions of the statement contract
  (`reports/proofs/PROOF-2_statement_contract.md`, section 2.2), and D12, Newton's law far
  away (the input I3 of the contract, OBSERVED).
* L2.1–L2.5: the lemmas of group 2.
* L2.6–L2.10: what the conservation of the count requires of the count in a frame's law of
  gravity (the author, 29 November 2026, msg_824: "We don't get to decide. The math, and
  conservation laws decide"). D8 (`CountCloses`) is a definition only. These theorems show:
  - L2.6–L2.8: D8 is equivalent, given a frame's law, to the count in that law being the count
    as the frame reads it (the file's CS-P14), to statement 2's weighing clause, and to the
    force on a held probe, counted in A's units, being Newton's law with the count at every
    place (statement 6's content).
  - L2.9: with Newton's law far away and the clock at A's rate far away, the count in a frame's
    law, in A's units, closes far away.
  - L2.10: nothing more follows from the premises formalized here. The static constant, with its
    clock `1 - L/(2r)`, satisfies the clock step with the ruler, a law of gravity, the far
    normalization and Newton's law far away, and fails D8 at every place outside `L`.
  So D8 is not a consequence of those premises. See `reports/proofs/PROOF-2_Basic.md`.

The count `Setting.M` is the complete count throughout (the author, 29 November 2026, msg_826:
"make sure we use the mass equivalent of all sources of potential energy"): every theorem here
is about that complete count.

Nothing of general relativity is a premise here.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-! ## 1. Definitions (D1–D12) -/

/-- D1. A's constants: `G` (fixed by Newton's law far away), `c`, and the count `M` (𝓜_enc)
inside the closed surface, in A's units. `M` is the complete count: the mass equivalent of every
energy inside the surface, each counted once — the rest energies, the kinetic energies, and the
mass equivalent of every source of potential energy (gravitational, electric and any other), the
binding energy of a bound arrangement included (the paper's Section 4, "Anything as a point
mass"; the file's CS-A22: `𝓜 = (E₁ + E₂ + U₁₂)/c²`, with `U₁₂/c²` negative for a bound pair).
No rest energy alone stands where the count belongs. -/
structure Setting where
  G : ℝ
  c : ℝ
  M : ℝ
  hG : 0 < G
  hc : 0 < c
  hM : 0 < M

namespace Setting
/-- D2. The count written as a length, `L = 2 G 𝓜_enc / c²`. -/
noncomputable def L (S : Setting) : ℝ := 2 * S.G * S.M / S.c ^ 2
end Setting

/-- D3. Statement 1: an energy that the frame held at `r` reads as `E` counts `f r * E` in A's
units. -/
def toA (f : ℝ → ℝ) (r E : ℝ) : ℝ := f r * E

/-- D4. Statement 2, by conversion: the count as the frame held at `r` reads it, `𝓜_enc / f r`. -/
noncomputable def countRead (S : Setting) (f : ℝ → ℝ) (r : ℝ) : ℝ := S.M / f r

/-- D5. Premise 3's clock step `d ln f = g_hold dℓ / c²` with statement 4's ruler `dℓ = dr / f`,
on `r > r₀`: `f' = g_hold / c²`. -/
def ClockStep (S : Setting) (f gHold : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r, r₀ < r → HasDerivAt f (gHold r / S.c ^ 2) r

/-- D6. A frame's law of gravity, holding the count `m r`: `g_hold r = G * m r / r²`. -/
def LawOfGravity (S : Setting) (m gHold : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r, r₀ < r → gHold r = S.G * m r / r ^ 2

/-- D7. The clock rate is set to 1 far away, where clocks agree with A's. -/
def FarNormalized (f : ℝ → ℝ) : Prop := Tendsto f atTop (𝓝 1)

/-- D8. The count closes: the count in each frame's law, converted to A's units, is the one
count. A definition only: L2.6–L2.10 say what the premises give for it. -/
def CountCloses (S : Setting) (f m : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r, r₀ < r → toA f r (m r) = S.M

/-- D9. The hidden static constant: one number, the far count, in every frame's law. -/
def staticConstant (S : Setting) : ℝ → ℝ := fun _ => S.M

/-- D10. The clock that the constant gives. -/
noncomputable def staticClock (S : Setting) (r : ℝ) : ℝ := 1 - S.L / (2 * r)

/-- D11. The clock that the count as each frame reads it gives. -/
noncomputable def fdrClock (S : Setting) (r : ℝ) : ℝ := Real.sqrt (1 - S.L / r)

/-- D12. Newton's law far from the count, which fixes `G` (the input I3, OBSERVED): far away the
acceleration that holds a frame at rest is `G 𝓜_enc / r²`. -/
def NewtonFarAway (S : Setting) (gHold : ℝ → ℝ) : Prop :=
  Tendsto (fun r => gHold r * r ^ 2) atTop (𝓝 (S.G * S.M))

/-! ## 2. The lemmas of group 2 (L2.1–L2.5) -/

/-- L2.1. -/
theorem L_pos (S : Setting) : 0 < S.L := by
  unfold Setting.L
  have := S.hG; have := S.hM; have := S.hc
  positivity

/-- L2.2. Statement 2 read back: the count as the frame reads it, converted to A's units, is
the count. -/
theorem toA_countRead (S : Setting) (f : ℝ → ℝ) (r : ℝ) (hf : f r ≠ 0) :
    toA f r (countRead S f r) = S.M := by
  unfold toA countRead
  field_simp

/-- L2.3. D5 is premise 3's clock step written as `d ln f / dr = (g_hold / c²) (1 / f)`. -/
theorem clockStep_of_logStep (S : Setting) (f gHold : ℝ → ℝ) (r₀ : ℝ)
    (hpos : ∀ r, r₀ < r → 0 < f r)
    (hlog : ∀ r, r₀ < r →
      HasDerivAt (fun x => Real.log (f x)) (gHold r / S.c ^ 2 * (1 / f r)) r) :
    ClockStep S f gHold r₀ := by
  intro r hr
  have hfr := hpos r hr
  have hexp := (hlog r hr).exp
  have heq : f =ᶠ[𝓝 r] fun x => Real.exp (Real.log (f x)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (Real.exp_log (hpos x hx)).symm
  have h2 := hexp.congr_of_eventuallyEq heq
  rw [Real.exp_log hfr] at h2
  convert h2 using 1
  field_simp

/-- L2.4. Premise 3's count fixes the clock ratio as the inverse ratio of the readings. -/
theorem count_fixes_clock_ratio (γ₁ γ₂ f₁ f₂ : ℝ) (hγ₂ : γ₂ ≠ 0) (hf₁ : f₁ ≠ 0)
    (hcount : γ₁ * f₁ = γ₂ * f₂) : f₂ / f₁ = γ₁ / γ₂ := by
  rw [div_eq_div_iff hf₁ hγ₂]
  linear_combination -hcount

/-- L2.5. Two functions with the same derivative on `(a, ∞)` and the same limit far away are
equal there. -/
theorem eqOn_of_hasDerivAt_of_tendsto (a l : ℝ) (u v u' : ℝ → ℝ)
    (hu : ∀ r, a < r → HasDerivAt u (u' r) r) (hv : ∀ r, a < r → HasDerivAt v (u' r) r)
    (hul : Tendsto u atTop (𝓝 l)) (hvl : Tendsto v atTop (𝓝 l)) :
    ∀ r, a < r → u r = v r := by
  have hwd : ∀ x ∈ Set.Ioi a, HasDerivAt (fun y => u y - v y) 0 x := by
    intro x hx
    have := (hu x hx).sub (hv x hx)
    rwa [sub_self] at this
  have hconst : ∀ x ∈ Set.Ioi a, ∀ y ∈ Set.Ioi a, u x - v x = u y - v y := by
    intro x hx y hy
    have := IsOpen.is_const_of_deriv_eq_zero (f := fun y => u y - v y) isOpen_Ioi
      isPreconnected_Ioi (fun z hz => (hwd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by simpa using (hwd z hz).deriv) hx hy
    simpa using this
  intro r hr
  have hwl : Tendsto (fun y => u y - v y) atTop (𝓝 (l - l)) := hul.sub hvl
  rw [sub_self] at hwl
  have hev : (fun y => u y - v y) =ᶠ[atTop] fun _ => u r - v r := by
    filter_upwards [eventually_gt_atTop a] with x hx
    exact hconst x hx r hr
  have hwr : Tendsto (fun y => u y - v y) atTop (𝓝 (u r - v r)) :=
    (tendsto_congr' hev).mpr tendsto_const_nhds
  have := tendsto_nhds_unique hwr hwl
  linarith

/-! ## 3. Two derivatives used by several pieces -/

/-- The derivative of `1 - L/r`: `L / r²`, at every `r ≠ 0`. -/
theorem hasDerivAt_one_sub_div (L x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun r => 1 - L / r) (L / x ^ 2) x := by
  have h := ((hasDerivAt_id x).inv hx).const_mul L |>.const_sub 1
  convert h using 1
  · funext r; simp [div_eq_mul_inv]
  · simp only [id]; field_simp

/-- The clock that the constant gives has the derivative `L/(2r²) = G 𝓜/(c² r²)`. -/
theorem hasDerivAt_staticClock (S : Setting) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (staticClock S) (S.G * S.M / r ^ 2 / S.c ^ 2) r := by
  have h := ((hasDerivAt_id r).const_mul 2).inv (by simp [hr.ne']) |>.const_mul S.L
    |>.const_sub 1
  have hc := S.hc.ne'
  convert h using 1
  · funext x; simp [staticClock, div_eq_mul_inv]
  · simp only [id, Setting.L]; field_simp

/-- The clock that the constant gives tends to 1 far away. -/
theorem tendsto_staticClock (S : Setting) : FarNormalized (staticClock S) := by
  unfold FarNormalized staticClock
  have h : Tendsto (fun r : ℝ => S.L / (2 * r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-! ## 4. What the conservation of the count requires (L2.6–L2.10) -/

/-- L2.6. D8 is the statement that the count in each frame's law is the count as that frame
reads it (the file's CS-P14 with statement 2's conversion). -/
theorem countCloses_iff_law_holds_countRead (S : Setting) (f m : ℝ → ℝ) (r₀ : ℝ)
    (hf : ∀ r, r₀ < r → f r ≠ 0) :
    CountCloses S f m r₀ ↔ ∀ r, r₀ < r → m r = countRead S f r := by
  constructor
  · intro h r hr
    have := h r hr
    unfold toA at this
    unfold countRead
    field_simp [hf r hr]
    linarith
  · intro h r hr
    rw [h r hr]
    exact toA_countRead S f r (hf r hr)

/-- L2.7. Given a frame's law, D8 is statement 2's weighing clause: the frame's own gravitational
acceleration times `r²` over `G` is the count as it reads it. -/
theorem countCloses_iff_weighing (S : Setting) (f m g : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hf : ∀ r, r₀ < r → f r ≠ 0) (hlaw : LawOfGravity S m g r₀) :
    CountCloses S f m r₀ ↔ ∀ r, r₀ < r → g r * r ^ 2 / S.G = countRead S f r := by
  rw [countCloses_iff_law_holds_countRead S f m r₀ hf]
  have hm : ∀ r, r₀ < r → g r * r ^ 2 / S.G = m r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    rw [hlaw r hr]
    have := S.hG.ne'
    field_simp
  constructor
  · intro h r hr; rw [hm r hr, h r hr]
  · intro h r hr; rw [← hm r hr, h r hr]

/-- L2.8. Given a frame's law, D8 is the statement that the force on a held probe, per unit of
its rest energy over `c²` and counted in A's units, is Newton's law with the count at every
place (statement 6's content, `f g_hold = G 𝓜_enc / r²`). -/
theorem countCloses_iff_counted_force_newton (S : Setting) (f m g : ℝ → ℝ) (r₀ : ℝ)
    (hr₀ : 0 ≤ r₀) (hlaw : LawOfGravity S m g r₀) :
    CountCloses S f m r₀ ↔ ∀ r, r₀ < r → f r * g r = S.G * S.M / r ^ 2 := by
  have hG := S.hG.ne'
  constructor
  · intro h r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have := h r hr
    unfold toA at this
    rw [hlaw r hr, ← this]
    field_simp
  · intro h r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    have h1 := h r hr
    rw [hlaw r hr] at h1
    unfold toA
    calc f r * m r = (f r * (S.G * m r / r ^ 2)) * r ^ 2 / S.G := by field_simp
      _ = (S.G * S.M / r ^ 2) * r ^ 2 / S.G := by rw [h1]
      _ = S.M := by field_simp

/-- L2.9. What the premises give: with Newton's law far away and the clock at A's rate far
away, the count in a frame's law, in A's units, closes far away. -/
theorem count_closes_far_away (S : Setting) (f m g : ℝ → ℝ) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (hlaw : LawOfGravity S m g r₀) (hfar : FarNormalized f) (hN : NewtonFarAway S g) :
    Tendsto (fun r => toA f r (m r)) atTop (𝓝 S.M) := by
  have hG := S.hG.ne'
  have hm : Tendsto m atTop (𝓝 S.M) := by
    have h1 : Tendsto (fun r => g r * r ^ 2 / S.G) atTop (𝓝 (S.G * S.M / S.G)) :=
      hN.div_const S.G
    rw [mul_div_cancel_left₀ _ hG] at h1
    refine (tendsto_congr' ?_).mp h1
    filter_upwards [eventually_gt_atTop r₀] with r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt hr₀ hr).ne'
    rw [hlaw r hr]
    field_simp
  have := hfar.mul hm
  simpa [toA] using this

/-- L2.10. Nothing more follows from the premises formalized here: the static constant with its
clock satisfies the clock step with the ruler, a law of gravity, the far normalization and
Newton's law far away, and fails D8 at every place outside `L`. -/
theorem countCloses_not_forced (S : Setting) :
    ∃ f g m : ℝ → ℝ, (∀ r, S.L < r → 0 < f r) ∧ ClockStep S f g S.L ∧
      LawOfGravity S m g S.L ∧ FarNormalized f ∧ NewtonFarAway S g ∧
      ∀ r, S.L < r → toA f r (m r) ≠ S.M := by
  have hL := L_pos S
  refine ⟨staticClock S, fun r => S.G * S.M / r ^ 2, staticConstant S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hr0 : 0 < r := hL.trans hr
    unfold staticClock
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  · intro r hr
    exact hasDerivAt_staticClock S r (hL.trans hr)
  · intro r _; rfl
  · exact tendsto_staticClock S
  · unfold NewtonFarAway
    refine (tendsto_congr' ?_).mpr tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp
  · intro r hr h
    have hr0 : 0 < r := hL.trans hr
    unfold toA staticClock staticConstant at h
    have hM := S.hM
    have h2 : S.L / (2 * r) * S.M = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have : 0 < S.L / (2 * r) := by positivity
      linarith
    · linarith

/-! ## 5. Axioms -/

#print axioms L_pos
#print axioms toA_countRead
#print axioms clockStep_of_logStep
#print axioms count_fixes_clock_ratio
#print axioms eqOn_of_hasDerivAt_of_tendsto
#print axioms hasDerivAt_one_sub_div
#print axioms hasDerivAt_staticClock
#print axioms tendsto_staticClock
#print axioms countCloses_iff_law_holds_countRead
#print axioms countCloses_iff_weighing
#print axioms countCloses_iff_counted_force_newton
#print axioms count_closes_far_away
#print axioms countCloses_not_forced

end Proofs.KnownFalse.HiddenStaticConstant
