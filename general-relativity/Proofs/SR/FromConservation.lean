import Mathlib
import Proofs.FieldEquations.OneBody

/-!
# SR-1 · FromConservation: special relativity at one place, from the conservation laws

Module `Proofs.SR.FromConservation` (task SR-1 Lean, 1 December 2026). Imports Mathlib, and
FIELD-1's `Proofs.FieldEquations.OneBody` for one theorem only (`ruler_from_two_integrals_derived`,
SR-L19 (b), which applies OB-4's `ruler_from_two_integrals`).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The derivation is `DERIVE_SR1.md` (wp10_gr/sr_from_conservation); the targets are
`LEAN_TARGETS_SR1.md` there: 26 targets, 43 statements, here at their exact strength, with the
numbers SR-L1 to SR-L26. Section and equation numbers below are the derivation's.

The author's words (HINTS): msg_983, on the line "Special relativity at one place gives the ruler
1/f. It is IMPORT": "Can we prove this from conservation laws?"; msg_985: "go." msg_609: "include
the proof in an appendic that Special relativity obeys conservation laws".

## The premises, each a named hypothesis, at its label

Every physical premise enters a theorem as a named hypothesis. None is a Lean axiom. The docstring
of each theorem names the label of each hypothesis. The docstrings are narrative only: what a
theorem proves is its statement.

* A3-E. Energy: with nothing crossing a closed surface, the complete energy inside, every kind
  added in once in one frame's units, is the same before and after a meeting. AXIOM A3, item 1.
* A3-P. Momentum: the total momentum is the same before and after a meeting at one place. AXIOM A3,
  item 4. A3's clause on separated bodies is not used anywhere here.
* A3-M. The momentum clause of the amount of energy: a body's momentum is its complete energy
  times its velocity times one constant `χ` for all bodies, `P = χ H V`. An unconfirmed reading of
  A3 (gap D-2).
* The anchor, "every uniformly moving frame is valid" (msg_609), in three clauses. A-1: each
  state of uniform motion has a frame of clocks and rulers of one make. A-2: in each, the premises
  hold in the same form, with the same constants and the same body functions. A-3: no frame is
  marked: the relation between two frames depends only on their relative motion, the relative
  place of their origins and the relative directions of their axes. The author's anchor; the
  split into three clauses is the derivation's (UNTRACED as a split).
* S-H. Space and time are the same at every place and every time. S-I. Space is the same in every
  direction. Readings of registry 1.0, unconfirmed (gap D-1).
* REG. Continuity in the coordinates and in the relative velocity; relative velocities fill an
  interval around zero. Mathematical regularity, with an everyday observation.
* O-MERGE. Two identical bodies meeting with equal and opposite velocities can stay together,
  nothing leaving. OBSERVED. O-MOTION. The energy of motion is not zero. OBSERVED.
* O-GLANCE. Two identical bodies can meet and leave with their sideways velocities reversed.
  OBSERVED (SR-L21 only). V. Momentum along the velocity, `p = m(|u|) u` (SR-L21 only).
* Registry 3.2. `C` is the unit in which every speed is expressed: `κ = 1/c²` (SR-L19).
* U-MOM. The unit of momentum, `χ = κ` (SR-L14). A choice of unit.
* For OB-4's use (SR-L19 only): P4 (the falling frame keeps A's clock and rulers; F12, FOLLOWS
  (PROSE ONLY)), BRIDGE (at the event of passing the observer on a platform has the clock and
  rulers of the uniformly moving frame that shares its velocity there; HINT), LOCAL (S-H and S-I
  hold in the small around a place where the clock rate changes from place to place; UNTRACED).
  These three are carried by the one hypothesis `hB` of SR-L19.

## What it proves

* Part 2, the change of frame (SR-L1 to SR-L9): linear (SR-L1); each frame reads the other at the
  opposite velocity, a result (SR-L2); the inverse (SR-L3); one constant `κ` from two changes in a
  row (SR-L4); the coefficient `A = 1/√(1 − κ v²)` (SR-L5); `κ < 0` excluded (SR-L6); composition
  stays inside and the factor composes (SR-L7); the moving clock and the moving ruler (SR-L8,
  SR-L9).
* Part 3, the amount of energy excludes the Galilean case (SR-L10 to SR-L13): one meeting in two
  frames gives one equation for the energy function (SR-L10); for `κ = 0` no energy of motion, so
  with O-MOTION `κ ≠ 0` (SR-L11); for `κ > 0`, `H = γ E₀` (SR-L12); the premises are met (SR-L13).
* Part 5 (SR-L14 to SR-L18): the unit of momentum, `dH = (κ/χ) V dP` (SR-L14); `H² − K²P² = E₀²`
  (SR-L15); a balance kept in one frame is kept in every frame (SR-L16; msg_609); the one speed
  that composition leaves unchanged (SR-L17); the ruler factor is the energy factor (SR-L18).
* The headline, SR-L19: OB-4's `hγv` and `hSR` in OB-4's exact form, and OB-4's conclusion
  without them, with the theorems that show the hypotheses can be met, separately and together
  (so that the headline does not hold by empty hypotheses).
* SR-L20: the other form of the import, `γ² = 1 + (γv)²/c²`. SR-L21: the second route, the
  glancing meeting, `m(W) = m(0) γ(W)`.
* Part 6, the test of the anchor (SR-L22 to SR-L26): the centre of the amount of energy moves
  uniformly (SR-L22); in one frame every positive energy function keeps the laws, and the model
  function `1 + w²/2` is neither `γ` for any `κ > 0` nor constant (SR-L23); held in every frame,
  the laws fix the ratios of the coefficients (SR-L24); one scale stays open, and the clause that
  no frame is marked closes it (SR-L25); one Planck's action in both frames would close it too
  (SR-L26).

## What is not proved here

* That every uniformly moving frame is valid: the anchor is a premise. SR-L23 and SR-L25 show how
  far the conservation laws reach: in one frame they give no second frame; in every frame they
  leave one scale of the moving frame's clocks and rulers open.
* The placing of the frames in OB-4 (P4, BRIDGE, LOCAL): the hypothesis `hB` of SR-L19.
* That light moves at `C`: no statement about light is a hypothesis of any theorem here except
  the algebra of SR-L26.
* Steps 1 and 2 of section 6.3 (the straight-line argument and the first-order equation) are not
  targets.

No metric is used, and nothing is stated through the paths of light (msg_988).

## Where it parts from general relativity

General relativity assumes its local clause A2 ("in a small freely falling laboratory special
relativity holds"). Here the content of that clause for free bodies, meetings at one place, clocks
and rulers follows from the anchor, the two readings of registry 1.0 and A3 with the momentum
clause of the amount of energy. The change of frame proved here joins two frames at one place;
nothing here joins the readings of frames at different places into one object for every observer
(general relativity's A1), and nothing here uses it.
-/

open Filter Topology

namespace Proofs.SR.FromConservation

/-- The factor of the change of frame with the constant `κ`: `1/√(1 − κ w²)`. A definition. -/
noncomputable def gam (κ w : ℝ) : ℝ := 1 / Real.sqrt (1 - κ * w ^ 2)

/-! ## Helpers on `gam` (mathematics) -/

/-- Helper. `gam κ w > 0` where `κ w² < 1`. -/
theorem gam_pos {κ w : ℝ} (hw : κ * w ^ 2 < 1) : 0 < gam κ w := by
  unfold gam
  have : 0 < Real.sqrt (1 - κ * w ^ 2) := Real.sqrt_pos.2 (by linarith)
  exact div_pos one_pos this

/-- Helper. `gam κ w² · (1 − κ w²) = 1` where `κ w² < 1`. -/
theorem gam_sq {κ w : ℝ} (hw : κ * w ^ 2 < 1) : gam κ w ^ 2 * (1 - κ * w ^ 2) = 1 := by
  unfold gam
  have h0 : 0 < 1 - κ * w ^ 2 := by linarith
  have hs : Real.sqrt (1 - κ * w ^ 2) ^ 2 = 1 - κ * w ^ 2 := Real.sq_sqrt h0.le
  rw [div_pow, hs, one_pow, div_mul_cancel₀ _ h0.ne']

/-- Helper. `gam κ 0 = 1`. -/
theorem gam_zero (κ : ℝ) : gam κ 0 = 1 := by
  simp [gam]

/-- Helper. `gam κ (−w) = gam κ w`. -/
theorem gam_neg (κ w : ℝ) : gam κ (-w) = gam κ w := by
  unfold gam
  rw [neg_sq]

/-! ## Part 2 of the derivation: the change of frame -/

/-- **SR-L1.** Linear, from "the same at every place and time" (2.2). If moving both origins to
one event leaves the relation `φ` between two frames' coordinates the same function, and `φ` is
continuous, then `φ` is additive and real-linear.

* `hshift`: S-H (moving the origin of a valid frame gives a valid frame; registry 1.0 as read,
  unconfirmed) with A-3 (the relation depends only on the relative motion; the author's anchor,
  msg_609).
* `hcont`: REG. -/
theorem linear_of_same_everywhere (φ : ℝ × ℝ → ℝ × ℝ)
    (hshift : ∀ X X₀ : ℝ × ℝ, φ X - φ X₀ = φ (X - X₀)) (hcont : Continuous φ) :
    (∀ X Y, φ (X + Y) = φ X + φ Y) ∧ ∀ (s : ℝ) (X : ℝ × ℝ), φ (s • X) = s • φ X := by
  have hadd : ∀ X Y, φ (X + Y) = φ X + φ Y := by
    intro X Y
    have h := hshift (X + Y) X
    rw [add_sub_cancel_left] at h
    rw [← h]
    abel
  refine ⟨hadd, ?_⟩
  intro s X
  let F : ℝ × ℝ →+ ℝ × ℝ := AddMonoidHom.mk' φ hadd
  exact map_real_smul F hcont s X

/-- **SR-L2 (first).** Each frame reads the other at the opposite velocity (2.5): a continuous
involution `ρ` of the interval of relative velocities that is odd and is not the identity is
`v ↦ −v`. Here `ρ v = −v A v / E v` is the velocity at which S′ reads S.

* `hinv`: the relation read back is a relation of the same kind (A-3, the author's anchor, msg_609).
* `hodd`: S-I (registry 1.0 as read, unconfirmed) with A-3, through the even and odd coefficients
  (2.2).
* `hcont`, `hmaps`: REG (relative velocities fill the interval).
* `hnot`: `ρ` is not the identity (the second theorem of SR-L2, from A-1 and REG).

Reciprocity is a result here, not a premise. -/
theorem reciprocity_of_involution (V₀ : ℝ) (hV : 0 < V₀) (ρ : ℝ → ℝ)
    (hcont : ContinuousOn ρ (Set.Ioo (-V₀) V₀))
    (hmaps : Set.MapsTo ρ (Set.Ioo (-V₀) V₀) (Set.Ioo (-V₀) V₀))
    (hinv : ∀ v ∈ Set.Ioo (-V₀) V₀, ρ (ρ v) = v)
    (hodd : ∀ v ∈ Set.Ioo (-V₀) V₀, ρ (-v) = -ρ v)
    (hnot : ∃ v ∈ Set.Ioo (-V₀) V₀, ρ v ≠ v) :
    ∀ v ∈ Set.Ioo (-V₀) V₀, ρ v = -v := by
  have hinj : Set.InjOn ρ (Set.Ioo (-V₀) V₀) := by
    intro x hx y hy hxy
    rw [← hinv x hx, ← hinv y hy, hxy]
  have hneg : ∀ v ∈ Set.Ioo (-V₀) V₀, -v ∈ Set.Ioo (-V₀) V₀ := by
    intro v hv
    exact Set.mem_Ioo.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rcases hcont.strictMonoOn_of_injOn_Ioo (by linarith) hinj with hmono | hanti
  · -- A rising involution is the identity, against `hnot`.
    exfalso
    obtain ⟨v, hv, hne⟩ := hnot
    rcases lt_trichotomy (ρ v) v with hlt | heq | hgt
    · have h := hmono (hmaps hv) hv hlt
      rw [hinv v hv] at h
      linarith
    · exact hne heq
    · have h := hmono hv (hmaps hv) hgt
      rw [hinv v hv] at h
      linarith
  · -- A falling odd involution is `v ↦ −v`.
    intro v hv
    rcases lt_trichotomy (ρ v) (-v) with hlt | heq | hgt
    · exfalso
      have h := hanti (hmaps hv) (hneg v hv) hlt
      rw [hinv v hv, hodd v hv] at h
      linarith
    · exact heq
    · exfalso
      have h := hanti (hneg v hv) (hmaps hv) hgt
      rw [hinv v hv, hodd v hv] at h
      linarith

/-- **SR-L2 (second).** `ρ v = −v A v / E v` is not the identity: near `0`, `A v` and `E v` are
positive, so `ρ v` has the sign opposite to `v`.

* `hA`, `hE`: REG. `hA0`, `hE0`: A-1 at `v = 0` (the two frames are one frame). -/
theorem rho_not_identity (A E : ℝ → ℝ) (hA : ContinuousAt A 0) (hE : ContinuousAt E 0)
    (hA0 : A 0 = 1) (hE0 : E 0 = 1) (V₀ : ℝ) (hV : 0 < V₀) :
    ∃ v ∈ Set.Ioo (-V₀) V₀, -v * A v / E v ≠ v := by
  have hA1 : (0 : ℝ) < A 0 := by rw [hA0]; norm_num
  have hE1 : (0 : ℝ) < E 0 := by rw [hE0]; norm_num
  have hApos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < A x := hA.eventually (eventually_gt_nhds hA1)
  have hEpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < E x := hE.eventually (eventually_gt_nhds hE1)
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), x < V₀ := eventually_lt_nhds hV
  have hright : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨v, ⟨⟨hAv, hEv⟩, hvV⟩, hv0⟩ :=
    ((((hApos.and hEpos).and hsmall).filter_mono nhdsWithin_le_nhds).and hright).exists
  refine ⟨v, Set.mem_Ioo.2 ⟨by linarith, hvV⟩, ?_⟩
  have hneg : -v * A v / E v < 0 := by
    apply div_neg_of_neg_of_pos _ hEv
    nlinarith
  exact ne_of_lt (hneg.trans hv0)

/-- **SR-L3.** The inverse (2.6): `A (A + v D) = 1` gives `D = (1 − A²)/(v A)`.

* `hinv`: the relation read back is the relation with `−v` (SR-L2, with the even and odd
  coefficients of 2.4; A-3, S-I). -/
theorem inverse_condition (A D v : ℝ) (hv : v ≠ 0) (hA : A ≠ 0)
    (hinv : A * (A + v * D) = 1) : D = (1 - A ^ 2) / (v * A) := by
  rw [eq_div_iff (mul_ne_zero hv hA)]
  linear_combination hinv

/-- **SR-L4.** Two changes in a row give one constant (2.7): `D v = −κ v A v` with one `κ`.

* `hdiag`: the product of two changes has equal entries on its diagonal, because it is again a
  change of frame (A-2 for the composed frame, A-3; the author's anchor, msg_609).
* `h0`: REG (the interval holds a nonzero velocity). `hA`: from SR-L5's `A² (1 − κ v²) = 1`, or
  from `A > 0`. -/
theorem group_constant (A D : ℝ → ℝ) (I : Set ℝ)
    (hA : ∀ v ∈ I, A v ≠ 0)
    (h0 : ∃ v₀ ∈ I, v₀ ≠ 0)
    (hdiag : ∀ v₁ ∈ I, ∀ v₂ ∈ I, v₂ * A v₂ * D v₁ = v₁ * A v₁ * D v₂) :
    ∃ κ : ℝ, ∀ v ∈ I, D v = -κ * v * A v := by
  obtain ⟨v₀, hv₀I, hv₀⟩ := h0
  have hden : v₀ * A v₀ ≠ 0 := mul_ne_zero hv₀ (hA v₀ hv₀I)
  refine ⟨-(D v₀ / (v₀ * A v₀)), fun v hv => ?_⟩
  have h := hdiag v hv v₀ hv₀I
  have e : D v = D v₀ * v * A v / (v₀ * A v₀) := by
    rw [eq_div_iff hden]
    linear_combination h
  rw [e]
  ring

/-- **SR-L5 (first).** The coefficient (2.8): `A (A + v D) = 1` with `D = −κ v A` gives
`A² (1 − κ v²) = 1`.

* `hinv`: SR-L3's condition (A-3, S-I). `hD`: SR-L4 (A-2, A-3). -/
theorem coeff_sq (A D κ v : ℝ) (hinv : A * (A + v * D) = 1) (hD : D = -κ * v * A) :
    A ^ 2 * (1 - κ * v ^ 2) = 1 := by
  subst hD
  linear_combination hinv

/-- **SR-L5 (second).** A positive coefficient with `A² (1 − κ v²) = 1` is `gam κ v`, and
`1 − κ v² > 0` (2.9).

* `hA`: `A` is continuous, never zero and `A 0 = 1` (REG, A-1). -/
theorem coeff_eq_gam (A κ v : ℝ) (hA : 0 < A) (hsq : A ^ 2 * (1 - κ * v ^ 2) = 1) :
    0 < 1 - κ * v ^ 2 ∧ A = gam κ v := by
  have hA2 : 0 < A ^ 2 := pow_pos hA 2
  have h0 : 0 < 1 - κ * v ^ 2 := by
    by_contra hneg
    have hle := not_lt.1 hneg
    nlinarith
  refine ⟨h0, ?_⟩
  unfold gam
  have e : 1 - κ * v ^ 2 = (1 / A) ^ 2 := by
    rw [div_pow, one_pow, eq_div_iff hA2.ne']
    linear_combination hsq
  rw [e, Real.sqrt_sq (div_pos one_pos hA).le, one_div_one_div]

/-- **SR-L6 (first).** `κ < 0` does not occur, on an interval `(−V₀, V₀)` (2.8): the composition
cannot keep every two relative velocities inside with a positive coefficient.

The negated statement is what (2.7) with `A > 0` requires: `A(v₁ ⊕ v₂) = A(v₁)A(v₂)(1 + κv₁v₂) > 0`,
and the composed velocity is again a relative velocity of valid frames (A-2, A-3, REG). -/
theorem no_negative_kappa (κ V₀ : ℝ) (hκ : κ < 0) (hV : 0 < V₀) :
    ¬ (∀ v₁ v₂ : ℝ, |v₁| < V₀ → |v₂| < V₀ →
        0 < 1 + κ * v₁ * v₂ ∧ |(v₁ + v₂) / (1 + κ * v₁ * v₂)| < V₀) := by
  intro h
  have hv0 : 0 < 3 * V₀ / 4 := by positivity
  have hvabs : |3 * V₀ / 4| < V₀ := by rw [abs_of_pos hv0]; linarith
  obtain ⟨hpos, hlt⟩ := h (3 * V₀ / 4) (3 * V₀ / 4) hvabs hvabs
  have hq := (abs_lt.1 hlt).2
  rw [div_lt_iff₀ hpos] at hq
  have hk : κ * (3 * V₀ / 4) * (3 * V₀ / 4) < 0 := by
    have : 0 < (3 * V₀ / 4) * (3 * V₀ / 4) := mul_pos hv0 hv0
    nlinarith
  nlinarith [mul_neg_of_pos_of_neg hV hk]

/-- **SR-L6 (second).** `κ < 0` does not occur when the relative velocities fill the whole line:
at `v₁ = v₂ = 1/√(−κ)`, `1 + κ v₁ v₂ = 0`. -/
theorem no_negative_kappa_line (κ : ℝ) (hκ : κ < 0) :
    ¬ (∀ v₁ v₂ : ℝ, 0 < 1 + κ * v₁ * v₂) := by
  intro h
  have hpos : 0 < -κ := by linarith
  have hs : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt hpos.le
  have h1 := h (1 / Real.sqrt (-κ)) (1 / Real.sqrt (-κ))
  have e : κ * (1 / Real.sqrt (-κ)) * (1 / Real.sqrt (-κ)) = -1 := by
    have e1 : κ * (1 / Real.sqrt (-κ)) * (1 / Real.sqrt (-κ)) = κ / Real.sqrt (-κ) ^ 2 := by
      ring
    rw [e1, hs, div_neg, div_self hκ.ne]
  linarith

/-- **SR-L7 (first).** For `κ ≥ 0` the composition of two relative velocities stays inside:
`1 + κ v₁ v₂ > 0` and `κ (v₁ ⊕ v₂)² < 1` (2.8). Mathematics, on
`(1 + κuv)² − κ(u + v)² = (1 − κu²)(1 − κv²)`. -/
theorem compose_inside (κ v₁ v₂ : ℝ) (hκ : 0 ≤ κ) (h₁ : κ * v₁ ^ 2 < 1) (h₂ : κ * v₂ ^ 2 < 1) :
    0 < 1 + κ * v₁ * v₂ ∧ κ * ((v₁ + v₂) / (1 + κ * v₁ * v₂)) ^ 2 < 1 := by
  have ha : 0 ≤ κ * v₁ ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have hb : 0 ≤ κ * v₂ ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have hprod : (κ * v₁ * v₂) ^ 2 < 1 := by
    have e : (κ * v₁ * v₂) ^ 2 = (κ * v₁ ^ 2) * (κ * v₂ ^ 2) := by ring
    rw [e]
    nlinarith [mul_nonneg ha (sub_nonneg.2 h₂.le)]
  have hp : 0 < 1 + κ * v₁ * v₂ := by nlinarith [sq_nonneg (1 + κ * v₁ * v₂)]
  refine ⟨hp, ?_⟩
  rw [div_pow, mul_div_assoc', div_lt_one (pow_pos hp 2)]
  have id : (1 + κ * v₁ * v₂) ^ 2 - κ * (v₁ + v₂) ^ 2 =
      (1 - κ * v₁ ^ 2) * (1 - κ * v₂ ^ 2) := by ring
  have : 0 < (1 - κ * v₁ ^ 2) * (1 - κ * v₂ ^ 2) := mul_pos (by linarith) (by linarith)
  nlinarith [id, this]

/-- **SR-L7 (second).** The factor composes: `gam(u ⊕ v) = gam u · gam v · (1 + κuv)` (2.7, 3.7).
Mathematics. -/
theorem gam_compose (κ u v : ℝ) (hκ : 0 ≤ κ) (hu : κ * u ^ 2 < 1) (hv : κ * v ^ 2 < 1) :
    gam κ ((u + v) / (1 + κ * u * v)) = gam κ u * gam κ v * (1 + κ * u * v) := by
  obtain ⟨hp, _⟩ := compose_inside κ u v hκ hu hv
  have hX : 0 < gam κ u * gam κ v * (1 + κ * u * v) :=
    mul_pos (mul_pos (gam_pos hu) (gam_pos hv)) hp
  have hsq : (gam κ u * gam κ v * (1 + κ * u * v)) ^ 2 *
      (1 - κ * ((u + v) / (1 + κ * u * v)) ^ 2) = 1 := by
    have e1 := gam_sq hu
    have e2 := gam_sq hv
    have hp0 : (1 + κ * u * v) ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne'
    have e : 1 - κ * ((u + v) / (1 + κ * u * v)) ^ 2 =
        (1 - κ * u ^ 2) * (1 - κ * v ^ 2) / (1 + κ * u * v) ^ 2 := by
      rw [eq_div_iff hp0, div_pow, sub_mul, one_mul, mul_div_assoc', div_mul_cancel₀ _ hp0]
      ring
    rw [e]
    calc (gam κ u * gam κ v * (1 + κ * u * v)) ^ 2 *
          ((1 - κ * u ^ 2) * (1 - κ * v ^ 2) / (1 + κ * u * v) ^ 2)
        = (gam κ u ^ 2 * (1 - κ * u ^ 2)) * (gam κ v ^ 2 * (1 - κ * v ^ 2)) *
            ((1 + κ * u * v) ^ 2 / (1 + κ * u * v) ^ 2) := by ring
      _ = 1 := by rw [e1, e2, div_self hp0]; ring
  exact ((coeff_eq_gam _ κ _ hX hsq).2).symm

/-- Helper. The factor composes with the opposite velocity:
`gam((v − u)/(1 − κuv)) = gam u · gam v · (1 − κuv)`. Mathematics. -/
theorem gam_compose_sub (κ u v : ℝ) (hκ : 0 ≤ κ) (hu : κ * u ^ 2 < 1) (hv : κ * v ^ 2 < 1) :
    gam κ ((v - u) / (1 - κ * u * v)) = gam κ u * gam κ v * (1 - κ * u * v) := by
  have hu' : κ * (-u) ^ 2 < 1 := by rwa [neg_sq]
  have h := gam_compose κ (-u) v hκ hu' hv
  rw [gam_neg] at h
  have e : (-u + v) / (1 + κ * -u * v) = (v - u) / (1 - κ * u * v) := by
    congr 1 <;> ring
  rw [e] at h
  rw [h]
  ring

/-- **SR-L8.** The moving clock (2.11): a clock at rest in S′ is at `x = v t` in S, and its time
`t′ = A (t − κ v x)` is `t / A`. With SR-L5, `t/A = t √(1 − κ v²)`.

* `hsq`: SR-L5 (the anchor, S-H, S-I, REG). -/
theorem moving_clock (A κ v t : ℝ) (hsq : A ^ 2 * (1 - κ * v ^ 2) = 1) :
    A * (t - κ * v * (v * t)) = t / A := by
  have hA : A ≠ 0 := by
    rintro rfl
    norm_num at hsq
  rw [eq_div_iff hA]
  linear_combination t * hsq

/-- **SR-L9.** The moving ruler (2.12): a rod at rest in S′ with its ends at `x′ = 0` and
`x′ = ℓ₀`, both ends marked at one moment `t` of S, has the length `ℓ₀ / A` in S. So a stretch
`dr` of S holds `A·dr` of the moving frame's unit rods: the ruler factor is `A`. -/
theorem moving_ruler (A v t x₁ x₂ ℓ₀ : ℝ) (hA : A ≠ 0)
    (h₁ : A * (x₁ - v * t) = 0) (h₂ : A * (x₂ - v * t) = ℓ₀) : x₂ - x₁ = ℓ₀ / A := by
  rw [eq_div_iff hA]
  linear_combination h₂ - h₁

/-! ## Part 3 of the derivation: the amount of energy excludes the Galilean case -/

/-- **SR-L10.** One meeting in two frames gives one equation for the energy function (3.3), (FE):
`H(u ⊕ v)(1 − κuv) = H((v − u)/(1 − κuv))(1 + κuv)` for `u ≠ 0`. It holds for `κ = 0` too.

`Hb u v` is the energy, read in S′, of the lump made from two identical bodies at `+u` and `−u` in
S; in S′ the lump moves at `v`.

* `hE`: A3-E in S′ (3.2; AXIOM A3).
* `hP`: A3-P with A3-M in S′ (3.3; AXIOM A3, and the momentum clause of the amount of energy, an
  unconfirmed reading of A3, gap D-2).
* That the same `H` serves in S and in S′: the anchor, A-2 (msg_609). That the two bodies can stay
  together: O-MERGE (OBSERVED). The velocities in S′ are those of SR-L7's composition. -/
theorem merge_FE (κ χ : ℝ) (hκ : 0 ≤ κ) (hχ : χ ≠ 0) (H : ℝ → ℝ) (Hb : ℝ → ℝ → ℝ)
    (hE : ∀ u v : ℝ, κ * u ^ 2 < 1 → κ * v ^ 2 < 1 →
      H ((u + v) / (1 + κ * u * v)) + H ((v - u) / (1 - κ * u * v)) = Hb u v)
    (hP : ∀ u v : ℝ, κ * u ^ 2 < 1 → κ * v ^ 2 < 1 →
      χ * H ((u + v) / (1 + κ * u * v)) * ((u + v) / (1 + κ * u * v)) +
        χ * H ((v - u) / (1 - κ * u * v)) * ((v - u) / (1 - κ * u * v)) = χ * Hb u v * v) :
    ∀ u v : ℝ, κ * u ^ 2 < 1 → κ * v ^ 2 < 1 → u ≠ 0 →
      H ((u + v) / (1 + κ * u * v)) * (1 - κ * u * v) =
        H ((v - u) / (1 - κ * u * v)) * (1 + κ * u * v) := by
  intro u v hu hv hu0
  have hp : 0 < 1 + κ * u * v := (compose_inside κ u v hκ hu hv).1
  have hq : 0 < 1 - κ * u * v := by
    have h := (compose_inside κ (-u) v hκ (by rwa [neg_sq]) hv).1
    have e : 1 + κ * -u * v = 1 - κ * u * v := by ring
    rwa [e] at h
  have hv1 : 1 - κ * v ^ 2 ≠ 0 := (show (0 : ℝ) < 1 - κ * v ^ 2 by linarith).ne'
  have e1 := hE u v hu hv
  have e2 := hP u v hu hv
  generalize ha : (u + v) / (1 + κ * u * v) = a at e1 e2
  generalize hb : (v - u) / (1 - κ * u * v) = b at e1 e2
  generalize hX : H a = X at e1 e2
  generalize hY : H b = Y at e1 e2
  have h1 : χ * (X * a + Y * b - v * (X + Y)) = 0 := by
    linear_combination e2 - χ * v * e1
  have h2 : X * a + Y * b - v * (X + Y) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hχ
    · exact h
  have hap : a * (1 + κ * u * v) = u + v := by rw [← ha]; exact div_mul_cancel₀ _ hp.ne'
  have hbq : b * (1 - κ * u * v) = v - u := by rw [← hb]; exact div_mul_cancel₀ _ hq.ne'
  have h3 : u * (1 - κ * v ^ 2) * (X * (1 - κ * u * v) - Y * (1 + κ * u * v)) = 0 := by
    linear_combination (1 + κ * u * v) * (1 - κ * u * v) * h2 - X * (1 - κ * u * v) * hap -
      Y * (1 + κ * u * v) * hbq
  have h4 : X * (1 - κ * u * v) - Y * (1 + κ * u * v) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hu0
      · exact absurd h' hv1
    · exact h
  linarith

/-- **SR-L11 (first).** `κ = 0`: no energy of motion (3.4). If `H(u + v) = H(v − u)` for every
`u ≠ 0` and every `v`, then `H w = H 0` for every `w`. -/
theorem galilean_no_energy_of_motion (H : ℝ → ℝ)
    (hFE : ∀ u v : ℝ, u ≠ 0 → H (u + v) = H (v - u)) : ∀ w : ℝ, H w = H 0 := by
  intro w
  by_cases hw : w = 0
  · rw [hw]
  · have h := hFE (w / 2) (w / 2) (div_ne_zero hw two_ne_zero)
    rwa [add_halves, sub_self] at h

/-- **SR-L11 (second).** The Galilean change of frame is excluded: with the momentum clause of
the amount of energy held in every frame of the Galilean change, a body has no energy of motion,
against O-MOTION.

* `hE`, `hP`: A3-E, and A3-P with A3-M (AXIOM A3; A3-M an unconfirmed reading of A3, gap D-2), in
  every frame of the Galilean change (A-2 with `κ = 0`; the author's anchor, msg_609). O-MERGE
  (OBSERVED): the lump.
* `hmotion`: O-MOTION (OBSERVED). -/
theorem galilean_excluded (χ : ℝ) (hχ : χ ≠ 0) (H : ℝ → ℝ) (Hb : ℝ → ℝ → ℝ)
    (hE : ∀ u v : ℝ, H (u + v) + H (v - u) = Hb u v)
    (hP : ∀ u v : ℝ, χ * H (u + v) * (u + v) + χ * H (v - u) * (v - u) = χ * Hb u v * v)
    (hmotion : ∃ w : ℝ, H w ≠ H 0) : False := by
  have hFE : ∀ u v : ℝ, u ≠ 0 → H (u + v) = H (v - u) := by
    intro u v hu
    have h : χ * u * (H (u + v) - H (v - u)) = 0 := by
      linear_combination hP u v - χ * v * hE u v
    rcases mul_eq_zero.1 h with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hχ
      · exact absurd h'' hu
    · linarith
  obtain ⟨w, hw⟩ := hmotion
  exact hw (galilean_no_energy_of_motion H hFE w)

/-- **SR-L12.** `κ > 0`: the energy of a moving body (3.4), `H w = H 0 · gam κ w` on
`κ w² < 1`, from (FE).

* `hFE`: SR-L10 (A3-E, A3-P, A3-M, A-2, O-MERGE). -/
theorem energy_function (κ : ℝ) (hκ : 0 < κ) (H : ℝ → ℝ)
    (hFE : ∀ u v : ℝ, κ * u ^ 2 < 1 → κ * v ^ 2 < 1 → u ≠ 0 →
      H ((u + v) / (1 + κ * u * v)) * (1 - κ * u * v) =
        H ((v - u) / (1 - κ * u * v)) * (1 + κ * u * v)) :
    ∀ w : ℝ, κ * w ^ 2 < 1 → H w = H 0 * gam κ w := by
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0
    rw [gam_zero, mul_one]
  have h0 : 0 < 1 - κ * w ^ 2 := by linarith
  have hs2 : Real.sqrt (1 - κ * w ^ 2) ^ 2 = 1 - κ * w ^ 2 := Real.sq_sqrt h0.le
  have hs0 : 0 < Real.sqrt (1 - κ * w ^ 2) := Real.sqrt_pos.2 h0
  have hgam : gam κ w = 1 / Real.sqrt (1 - κ * w ^ 2) := rfl
  rw [hgam]
  generalize Real.sqrt (1 - κ * w ^ 2) = s at hs2 hs0 ⊢
  have hkw : 0 < κ * w ^ 2 :=
    mul_pos hκ (lt_of_le_of_ne (sq_nonneg w) (Ne.symm (pow_ne_zero 2 hw0)))
  have hs1 : s < 1 := by nlinarith
  have hκw : κ * w ≠ 0 := mul_ne_zero hκ.ne' hw0
  have hkw2 : κ * w ^ 2 = (1 - s) * (1 + s) := by linear_combination hs2
  obtain ⟨u, hu1⟩ : ∃ u : ℝ, u * (κ * w) = 1 - s := ⟨(1 - s) / (κ * w), div_mul_cancel₀ _ hκw⟩
  have hk : κ * u ^ 2 * (1 + s) = 1 - s := by
    have h2 : κ * u ^ 2 * (κ * w ^ 2) = (1 - s) ^ 2 := by
      have e : κ * u ^ 2 * (κ * w ^ 2) = (u * (κ * w)) ^ 2 := by ring
      rw [e, hu1]
    rw [hkw2] at h2
    have h1s : 1 - s ≠ 0 := (show (0 : ℝ) < 1 - s by linarith).ne'
    have h3 : (1 - s) * (κ * u ^ 2 * (1 + s) - (1 - s)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h h1s
    · linarith
  have hku : κ * u ^ 2 < 1 := by nlinarith
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hu1
    linarith
  have hus : u * (1 + s) = w := by
    have h3 : κ * w * (u * (1 + s) - w) = 0 := by linear_combination (1 + s) * hu1 - hkw2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hκw
    · linarith
  have hden : 1 + κ * u * u ≠ 0 :=
    (show (0 : ℝ) < 1 + κ * u * u by nlinarith [mul_nonneg hκ.le (sq_nonneg u)]).ne'
  have hcomp : (u + u) / (1 + κ * u * u) = w := by
    rw [div_eq_iff hden]
    have h3 : (1 + s) * ((u + u) - w * (1 + κ * u * u)) = 0 := by
      linear_combination 2 * hus - w * hk
    rcases mul_eq_zero.1 h3 with h | h
    · exfalso; linarith
    · linarith
  have hzero : (u - u) / (1 - κ * u * u) = 0 := by rw [sub_self, zero_div]
  have h := hFE u u hku hku hu0
  rw [hcomp, hzero] at h
  rw [mul_one_div, eq_div_iff hs0.ne']
  linear_combination ((1 + s) * h + (H w + H 0) * hk) / 2

/-- **SR-L13.** The premises are met: with `H w = E₀ · gam κ w` and the lump's energy
`Hb u v = 2E₀ · gam κ u · gam κ v` (its rest energy `2E₀ · gam κ u`, times `gam κ v`), both
balances of SR-L10 hold. So SR-L10 and SR-L12 do not hold by empty hypotheses (3.7). -/
theorem lorentz_energy_meets_balances (κ χ E₀ : ℝ) (hκ : 0 < κ) (u v : ℝ)
    (hu : κ * u ^ 2 < 1) (hv : κ * v ^ 2 < 1) :
    E₀ * gam κ ((u + v) / (1 + κ * u * v)) + E₀ * gam κ ((v - u) / (1 - κ * u * v)) =
        2 * E₀ * gam κ u * gam κ v ∧
    χ * (E₀ * gam κ ((u + v) / (1 + κ * u * v))) * ((u + v) / (1 + κ * u * v)) +
      χ * (E₀ * gam κ ((v - u) / (1 - κ * u * v))) * ((v - u) / (1 - κ * u * v)) =
        χ * (2 * E₀ * gam κ u * gam κ v) * v := by
  have hp : 0 < 1 + κ * u * v := (compose_inside κ u v hκ.le hu hv).1
  have hq : 0 < 1 - κ * u * v := by
    have h := (compose_inside κ (-u) v hκ.le (by rwa [neg_sq]) hv).1
    have e : 1 + κ * -u * v = 1 - κ * u * v := by ring
    rwa [e] at h
  rw [gam_compose κ u v hκ.le hu hv, gam_compose_sub κ u v hκ.le hu hv]
  have hp0 := hp.ne'
  have hq0 := hq.ne'
  constructor
  · ring
  · field_simp
    ring

/-! ## Part 5 of the derivation: the results -/

/-- **SR-L14 (first).** `d gam/dw = κ w gam³` where `κ w² < 1`. Mathematics. -/
theorem gam_hasDerivAt (κ w : ℝ) (hw : κ * w ^ 2 < 1) :
    HasDerivAt (fun s => gam κ s) (κ * w * gam κ w ^ 3) w := by
  have h0 : 0 < 1 - κ * w ^ 2 := by linarith
  have hf : HasDerivAt (fun s => 1 - κ * s ^ 2) (-(κ * (2 * w))) w := by
    have h := ((hasDerivAt_pow 2 w).const_mul κ).const_sub 1
    convert h using 1
    norm_num
  have hsq := hf.sqrt h0.ne'
  have hs0 : Real.sqrt (1 - κ * w ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hd := (hasDerivAt_const w (1 : ℝ)).fun_div hsq hs0
  refine hd.congr_deriv ?_
  unfold gam
  field_simp
  ring

/-- **SR-L14 (second).** `d(gam · w)/dw = gam³` where `κ w² < 1`. Mathematics. -/
theorem gam_mul_hasDerivAt (κ w : ℝ) (hw : κ * w ^ 2 < 1) :
    HasDerivAt (fun s => gam κ s * s) (gam κ w ^ 3) w := by
  have h := (gam_hasDerivAt κ w hw).fun_mul (hasDerivAt_id' w)
  refine h.congr_deriv ?_
  linear_combination (-(gam κ w)) * gam_sq hw

/-- **SR-L14 (third).** The unit of momentum (5.2): with `H = E₀ · gam` and
`P = χ · E₀ · gam · w`, `dH/dw = (κ/χ) · w · dP/dw`. So `dH = w dP` exactly when `χ = κ`: the
choice of unit U-MOM. No force enters. -/
theorem work_identity (κ χ E₀ w : ℝ) (hχ : χ ≠ 0) :
    E₀ * (κ * w * gam κ w ^ 3) = (κ / χ) * w * (χ * E₀ * gam κ w ^ 3) := by
  rw [show (κ / χ) * w * (χ * E₀ * gam κ w ^ 3) = (χ / χ) * (E₀ * (κ * w * gam κ w ^ 3)) by ring,
    div_self hχ, one_mul]

/-- **SR-L15.** Energy, momentum and rest energy (5.1):
`H² − (κ/χ²) P² = E₀²`, with `H = E₀ gam`, `P = χ H w`. With `χ = κ = 1/K²` it is
`H² − K²P² = E₀²`. -/
theorem rest_energy_relation (κ χ E₀ w : ℝ) (hχ : χ ≠ 0) (hw : κ * w ^ 2 < 1) :
    (E₀ * gam κ w) ^ 2 - (κ / χ ^ 2) * (χ * (E₀ * gam κ w) * w) ^ 2 = E₀ ^ 2 := by
  have e := gam_sq hw
  rw [show (κ / χ ^ 2) * (χ * (E₀ * gam κ w) * w) ^ 2 =
      (χ ^ 2 / χ ^ 2) * (κ * E₀ ^ 2 * gam κ w ^ 2 * w ^ 2) by ring,
    div_self (pow_ne_zero 2 hχ), one_mul]
  linear_combination E₀ ^ 2 * e

/-- **SR-L16 (first).** A second frame (5.2): a body with rest energy `E₀` at velocity `w` in S
has, in the frame S′ moving at `V`, `H′ = gam V (H − (κ/χ) V P)` and `P′ = gam V (P − χ V H)`.
Mathematics, on the composition of SR-L7. -/
theorem energy_momentum_change_of_frame (κ χ E₀ w V : ℝ) (hκ : 0 < κ) (hχ : χ ≠ 0)
    (hw : κ * w ^ 2 < 1) (hV : κ * V ^ 2 < 1) :
    E₀ * gam κ ((w - V) / (1 - κ * w * V)) =
        gam κ V * (E₀ * gam κ w - (κ / χ) * V * (χ * (E₀ * gam κ w) * w)) ∧
    χ * (E₀ * gam κ ((w - V) / (1 - κ * w * V))) * ((w - V) / (1 - κ * w * V)) =
        gam κ V * (χ * (E₀ * gam κ w) * w - χ * V * (E₀ * gam κ w)) := by
  have hq : 0 < 1 - κ * V * w := by
    have h := (compose_inside κ (-V) w hκ.le (by rwa [neg_sq]) hw).1
    have e : 1 + κ * -V * w = 1 - κ * V * w := by ring
    rwa [e] at h
  have e : 1 - κ * w * V = 1 - κ * V * w := by ring
  rw [e, gam_compose_sub κ V w hκ.le hV hw]
  have hq0 := hq.ne'
  constructor
  · field_simp
  · field_simp

/-- **SR-L16 (second).** On a line: a balance kept by the observers of S is kept by the observers
moving at every `V` along the line of the bodies' velocities (5.2). In every direction, for
velocities in every real inner-product space: `variable_every_direction`
(`Proofs\General\CircumstancesCounterexamples.lean`), of which this is the instance `E = ℝ`. `hP`
rests on A3-M (UNTRACED, gap D-2). `E i`, `w i`: the rest energies
and velocities of the bodies before a meeting; `E' j`, `w' j`: after.

* `hE`, `hP`: the two balances in S (A3-E, A3-P with A3-M).

The conclusion: the two balances in the frame moving at `V`. -/
theorem balance_kept_in_every_frame {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (κ χ V : ℝ) (hκ : 0 < κ) (hχ : χ ≠ 0) (hV : κ * V ^ 2 < 1)
    (E : ι → ℝ) (w : ι → ℝ) (E' : ι' → ℝ) (w' : ι' → ℝ)
    (hw : ∀ i, κ * w i ^ 2 < 1) (hw' : ∀ j, κ * w' j ^ 2 < 1)
    (hE : ∑ i, E i * gam κ (w i) = ∑ j, E' j * gam κ (w' j))
    (hP : ∑ i, χ * (E i * gam κ (w i)) * w i = ∑ j, χ * (E' j * gam κ (w' j)) * w' j) :
    ∑ i, E i * gam κ ((w i - V) / (1 - κ * w i * V)) =
        ∑ j, E' j * gam κ ((w' j - V) / (1 - κ * w' j * V)) ∧
    ∑ i, χ * (E i * gam κ ((w i - V) / (1 - κ * w i * V))) * ((w i - V) / (1 - κ * w i * V)) =
        ∑ j, χ * (E' j * gam κ ((w' j - V) / (1 - κ * w' j * V))) *
          ((w' j - V) / (1 - κ * w' j * V)) := by
  have k1 : ∀ i, E i * gam κ ((w i - V) / (1 - κ * w i * V)) =
      gam κ V * (E i * gam κ (w i)) -
        gam κ V * (κ / χ) * V * (χ * (E i * gam κ (w i)) * w i) := by
    intro i
    rw [(energy_momentum_change_of_frame κ χ (E i) (w i) V hκ hχ (hw i) hV).1]
    ring
  have k1' : ∀ j, E' j * gam κ ((w' j - V) / (1 - κ * w' j * V)) =
      gam κ V * (E' j * gam κ (w' j)) -
        gam κ V * (κ / χ) * V * (χ * (E' j * gam κ (w' j)) * w' j) := by
    intro j
    rw [(energy_momentum_change_of_frame κ χ (E' j) (w' j) V hκ hχ (hw' j) hV).1]
    ring
  have k2 : ∀ i, χ * (E i * gam κ ((w i - V) / (1 - κ * w i * V))) *
      ((w i - V) / (1 - κ * w i * V)) =
      gam κ V * (χ * (E i * gam κ (w i)) * w i) - gam κ V * (χ * V) * (E i * gam κ (w i)) := by
    intro i
    rw [(energy_momentum_change_of_frame κ χ (E i) (w i) V hκ hχ (hw i) hV).2]
    ring
  have k2' : ∀ j, χ * (E' j * gam κ ((w' j - V) / (1 - κ * w' j * V))) *
      ((w' j - V) / (1 - κ * w' j * V)) =
      gam κ V * (χ * (E' j * gam κ (w' j)) * w' j) -
        gam κ V * (χ * V) * (E' j * gam κ (w' j)) := by
    intro j
    rw [(energy_momentum_change_of_frame κ χ (E' j) (w' j) V hκ hχ (hw' j) hV).2]
    ring
  constructor
  · simp only [k1, k1', Finset.sum_sub_distrib, ← Finset.mul_sum, hE, hP]
  · simp only [k2, k2', Finset.sum_sub_distrib, ← Finset.mul_sum, hE, hP]

/-- **SR-L17 (first).** The speed `w` with `κ w² = 1` is left unchanged by the composition with
every relative velocity `v` (2.10, 4.1, point 2). -/
theorem invariant_speed (κ w v : ℝ) (hw : κ * w ^ 2 = 1) (hv : κ * v ^ 2 < 1) :
    (w + v) / (1 + κ * w * v) = w := by
  have hne : 1 + κ * w * v ≠ 0 := by
    intro h
    have h1 : κ * w * v = -1 := by linarith
    have e : (κ * w * v) ^ 2 = κ * v ^ 2 * (κ * w ^ 2) := by ring
    rw [h1, hw] at e
    norm_num at e
    linarith
  rw [div_eq_iff hne]
  linear_combination (-v) * hw

/-- **SR-L17 (second).** It is the only such speed: if the composition with one `v ≠ 0` leaves
`w` unchanged, then `κ w² = 1` (2.10, 4.2). -/
theorem invariant_speed_only (κ w v : ℝ) (hv : v ≠ 0) (hne : 1 + κ * w * v ≠ 0)
    (h : (w + v) / (1 + κ * w * v) = w) : κ * w ^ 2 = 1 := by
  rw [div_eq_iff hne] at h
  have h2 : v * (κ * w ^ 2 - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h' | h'
  · exact absurd h' hv
  · linarith

/-- **SR-L18.** The ruler factor is the energy factor (5.3): `A w = H w / H 0`, and
`(H w / H 0)² (1 − κ w²) = 1`, for every `w` with `κ w² < 1`.

* `hApos`, `hinv`, `hD`: the change of frame, SR-L2 to SR-L5 (the anchor A-1 to A-3, msg_609; S-H,
  S-I, readings of registry 1.0, unconfirmed; REG).
* `hFE`: SR-L10 (A3-E, A3-P, A3-M; A-2; O-MERGE, OBSERVED).
* `hH0`: the rest energy is not zero. -/
theorem ruler_factor_eq_energy_factor (κ : ℝ) (hκ : 0 < κ) (A D H : ℝ → ℝ)
    (hApos : ∀ w, κ * w ^ 2 < 1 → 0 < A w)
    (hinv : ∀ w, κ * w ^ 2 < 1 → A w * (A w + w * D w) = 1)
    (hD : ∀ w, κ * w ^ 2 < 1 → D w = -κ * w * A w)
    (hH0 : H 0 ≠ 0)
    (hFE : ∀ u v : ℝ, κ * u ^ 2 < 1 → κ * v ^ 2 < 1 → u ≠ 0 →
      H ((u + v) / (1 + κ * u * v)) * (1 - κ * u * v) =
        H ((v - u) / (1 - κ * u * v)) * (1 + κ * u * v)) :
    ∀ w, κ * w ^ 2 < 1 →
      A w = H w / H 0 ∧ (H w / H 0) ^ 2 * (1 - κ * w ^ 2) = 1 := by
  intro w hw
  have hA : A w = gam κ w :=
    (coeff_eq_gam (A w) κ w (hApos w hw) (coeff_sq (A w) (D w) κ w (hinv w hw) (hD w hw))).2
  have hH : H w / H 0 = gam κ w := by
    rw [energy_function κ hκ H hFE w hw, mul_div_cancel_left₀ _ hH0]
  rw [hA, hH]
  exact ⟨rfl, gam_sq hw⟩

/-- **SR-L19 (a), the headline.** OB-4 without the import (5.3, 7.1): the two hypotheses `hγv`
and `hSR` of OB-4's `ruler_from_two_integrals`, in OB-4's exact form,
`γ r² (1 − v r²/c²) = 1` and `B r = γ r`, for every `r > r₀`. They are also the spine's
`OneBodyPremises.srClock` and `.srRuler`.

The hypotheses, at their labels:
* `hκc`: `K = C`, registry 3.2, the author's anchor (Part 4).
* `hApos`, `hinv`, `hD`: the change of frame, SR-L2 to SR-L5 (the anchor A-1 to A-3, msg_609;
  S-H and S-I, readings of registry 1.0, unconfirmed; REG).
* `hFE`: SR-L10 (A3-E, A3-P; A3-M, the momentum clause of the amount of energy, an unconfirmed
  reading of A3; A-2; O-MERGE, OBSERVED). That `κ > 0`: SR-L6 and SR-L11 (O-MOTION, OBSERVED);
  here it is carried by `hκc`.
* `hH0`: the rest energy is not zero.
* `hv`: the relative speed of the two frames lies inside `(−C, C)` (2.8).
* `hγ`: `γ` is the energy factor of a body at the relative speed `v r`. It is what `γ` means in
  premise 3's amount of energy `e = γ f`.
* `hB`: the ruler of the observer on a platform along the motion, against A's ruler, is the
  coefficient of the change of frame at the relative speed. It rests on (2.12) and on three
  premises that stay premises: P4 (the falling frame keeps A's clock and rulers; F12, FOLLOWS
  (PROSE ONLY)), BRIDGE (at the event of passing, the observer on a platform has the clock and
  rulers of the uniformly moving frame that shares its velocity there; HINT) and LOCAL (S-H and
  S-I hold in the small around `r`, where the clock rate changes from place to place;
  UNTRACED). -/
theorem ob4_hypotheses_from_conservation (c : ℝ) (hc : 0 < c) (κ : ℝ) (hκc : κ = 1 / c ^ 2)
    (A D H : ℝ → ℝ) (γ v B : ℝ → ℝ) (r₀ : ℝ)
    (hApos : ∀ w, κ * w ^ 2 < 1 → 0 < A w)
    (hinv : ∀ w, κ * w ^ 2 < 1 → A w * (A w + w * D w) = 1)
    (hD : ∀ w, κ * w ^ 2 < 1 → D w = -κ * w * A w)
    (hH0 : H 0 ≠ 0)
    (hFE : ∀ u w : ℝ, κ * u ^ 2 < 1 → κ * w ^ 2 < 1 → u ≠ 0 →
      H ((u + w) / (1 + κ * u * w)) * (1 - κ * u * w) =
        H ((w - u) / (1 - κ * u * w)) * (1 + κ * u * w))
    (hv : ∀ r, r₀ < r → κ * v r ^ 2 < 1)
    (hγ : ∀ r, r₀ < r → γ r = H (v r) / H 0)
    (hB : ∀ r, r₀ < r → B r = A (v r)) :
    (∀ r, r₀ < r → γ r ^ 2 * (1 - v r ^ 2 / c ^ 2) = 1) ∧ (∀ r, r₀ < r → B r = γ r) := by
  have hκ : 0 < κ := by rw [hκc]; exact div_pos one_pos (pow_pos hc 2)
  have key := ruler_factor_eq_energy_factor κ hκ A D H hApos hinv hD hH0 hFE
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h := (key (v r) (hv r hr)).2
    rw [← hγ r hr, hκc] at h
    have e : 1 / c ^ 2 * v r ^ 2 = v r ^ 2 / c ^ 2 := by ring
    rwa [e] at h
  · rw [hB r hr, hγ r hr]
    exact (key (v r) (hv r hr)).1

/-- **SR-L19 (b).** OB-4's conclusion without `hγv` and `hSR`: `γ = 1/f`, `v² = c²(1 − f²)`,
`B = 1/f`, `f B = 1`, by OB-4's `Proofs.FieldEquations.ruler_from_two_integrals` applied to the
two parts of SR-L19 (a).

* The hypotheses of SR-L19 (a), at the same labels (`hB`: P4, BRIDGE, LOCAL).
* `hf`, `hcount`: OB-4's own (premise 3: the clock rate is positive; the amount of energy
  `γ f = 1` of a body let go at infinite distance). -/
theorem ruler_from_two_integrals_derived (c : ℝ) (hc : 0 < c) (κ : ℝ) (hκc : κ = 1 / c ^ 2)
    (A D H : ℝ → ℝ) (f γ v B : ℝ → ℝ) (r₀ : ℝ)
    (hApos : ∀ w, κ * w ^ 2 < 1 → 0 < A w)
    (hinv : ∀ w, κ * w ^ 2 < 1 → A w * (A w + w * D w) = 1)
    (hD : ∀ w, κ * w ^ 2 < 1 → D w = -κ * w * A w)
    (hH0 : H 0 ≠ 0)
    (hFE : ∀ u w : ℝ, κ * u ^ 2 < 1 → κ * w ^ 2 < 1 → u ≠ 0 →
      H ((u + w) / (1 + κ * u * w)) * (1 - κ * u * w) =
        H ((w - u) / (1 - κ * u * w)) * (1 + κ * u * w))
    (hf : ∀ r, r₀ < r → 0 < f r)
    (hcount : ∀ r, r₀ < r → γ r * f r = 1)
    (hv : ∀ r, r₀ < r → κ * v r ^ 2 < 1)
    (hγ : ∀ r, r₀ < r → γ r = H (v r) / H 0)
    (hB : ∀ r, r₀ < r → B r = A (v r)) :
    ∀ r, r₀ < r → γ r = 1 / f r ∧ v r ^ 2 = c ^ 2 * (1 - f r ^ 2) ∧ B r = 1 / f r ∧
      f r * B r = 1 := by
  obtain ⟨h1, h2⟩ :=
    ob4_hypotheses_from_conservation c hc κ hκc A D H γ v B r₀ hApos hinv hD hH0 hFE hv hγ hB
  exact Proofs.FieldEquations.ruler_from_two_integrals c hc f γ v B r₀ hf hcount h1 h2

/-- **SR-L19 (c).** The derived premises of SR-L19 can be met: `A = H = gam κ` and
`D w = −κ w gam κ w` satisfy `hApos`, `hinv`, `hD` (by the form of `D`), `hH0` and `hFE`. -/
theorem derived_premises_nonempty (κ : ℝ) (hκ : 0 < κ) :
    (∀ w, κ * w ^ 2 < 1 → 0 < gam κ w) ∧
    (∀ w, κ * w ^ 2 < 1 → gam κ w * (gam κ w + w * (-κ * w * gam κ w)) = 1) ∧
    gam κ 0 ≠ 0 ∧
    (∀ u w : ℝ, κ * u ^ 2 < 1 → κ * w ^ 2 < 1 → u ≠ 0 →
      gam κ ((u + w) / (1 + κ * u * w)) * (1 - κ * u * w) =
        gam κ ((w - u) / (1 - κ * u * w)) * (1 + κ * u * w)) := by
  refine ⟨fun w hw => gam_pos hw, fun w hw => ?_, by rw [gam_zero]; norm_num,
    fun u w hu hw _ => ?_⟩
  · linear_combination gam_sq hw
  · rw [gam_compose κ u w hκ.le hu hw, gam_compose_sub κ u w hκ.le hu hw]
    ring

/-- **SR-L19 (d).** OB-4's setting can be met on `r > L`: with `κ = 1/c²`, `f = √(1 − L/r)`,
`v = c √(L/r)` and `γ = B = gam κ ∘ v`, the hypotheses `hf`, `hcount`, `hv` and `hγ` (with
`H = gam κ`) hold. (`hB` with `A = gam κ` and `B = gam κ ∘ v` holds by definition.) -/
theorem ob4_setting_nonempty (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    let κ := 1 / c ^ 2
    let f : ℝ → ℝ := fun r => Real.sqrt (1 - L / r)
    let v : ℝ → ℝ := fun r => c * Real.sqrt (L / r)
    (∀ r, L < r → 0 < f r) ∧
    (∀ r, L < r → gam κ (v r) * f r = 1) ∧
    (∀ r, L < r → κ * v r ^ 2 < 1) ∧
    (∀ r, L < r → gam κ (v r) = gam κ (v r) / gam κ 0) := by
  intro κ f v
  have hkv : ∀ r, L < r → κ * v r ^ 2 = L / r := by
    intro r hr
    have hr0 : 0 < r := hL.trans hr
    simp only [κ, v]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hL.le hr0.le)]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hc2, one_mul]
  have hLr : ∀ r, L < r → L / r < 1 := fun r hr => (div_lt_one (hL.trans hr)).2 hr
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact Real.sqrt_pos.2 (by linarith [hLr r hr])
  · have hs : 0 < Real.sqrt (1 - L / r) := Real.sqrt_pos.2 (by linarith [hLr r hr])
    unfold gam
    rw [hkv r hr]
    exact one_div_mul_cancel hs.ne'
  · rw [hkv r hr]
    exact hLr r hr
  · rw [gam_zero, div_one]

/-- Addition to the targets (a guard). The hypotheses of SR-L19 (a) and (b) are met all at once,
by one choice: `r₀ = L`, `κ = 1/c²`, `A = H = gam κ`, `D w = −κ w gam κ w`, `f = √(1 − L/r)`,
`v = c √(L/r)`, `γ = B = gam κ ∘ v`. So the headline does not hold by empty hypotheses, taken
together as well as one by one. -/
theorem headline_hypotheses_jointly_met (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    ∃ (κ : ℝ) (A D H f γ v B : ℝ → ℝ),
      κ = 1 / c ^ 2 ∧
      (∀ w, κ * w ^ 2 < 1 → 0 < A w) ∧
      (∀ w, κ * w ^ 2 < 1 → A w * (A w + w * D w) = 1) ∧
      (∀ w, κ * w ^ 2 < 1 → D w = -κ * w * A w) ∧
      H 0 ≠ 0 ∧
      (∀ u w : ℝ, κ * u ^ 2 < 1 → κ * w ^ 2 < 1 → u ≠ 0 →
        H ((u + w) / (1 + κ * u * w)) * (1 - κ * u * w) =
          H ((w - u) / (1 - κ * u * w)) * (1 + κ * u * w)) ∧
      (∀ r, L < r → 0 < f r) ∧
      (∀ r, L < r → γ r * f r = 1) ∧
      (∀ r, L < r → κ * v r ^ 2 < 1) ∧
      (∀ r, L < r → γ r = H (v r) / H 0) ∧
      (∀ r, L < r → B r = A (v r)) := by
  have hκ : 0 < 1 / c ^ 2 := div_pos one_pos (pow_pos hc 2)
  obtain ⟨c1, c2, c3, c4⟩ := derived_premises_nonempty (1 / c ^ 2) hκ
  obtain ⟨d1, d2, d3, d4⟩ := ob4_setting_nonempty c L hc hL
  exact ⟨1 / c ^ 2, gam (1 / c ^ 2), fun w => -(1 / c ^ 2) * w * gam (1 / c ^ 2) w,
    gam (1 / c ^ 2), fun r => Real.sqrt (1 - L / r),
    fun r => gam (1 / c ^ 2) (c * Real.sqrt (L / r)), fun r => c * Real.sqrt (L / r),
    fun r => gam (1 / c ^ 2) (c * Real.sqrt (L / r)),
    rfl, c1, c2, fun _ _ => rfl, c3, c4, d1, d2, d3, d4, fun _ _ => rfl⟩

/-- **SR-L20.** The other form of the import (7.1): `γ² (1 − v²/c²) = 1` is
`γ² = 1 + (γ v)²/c²`, with `γ v` the speed per unit of the body's own time. `Schwarzschild.lean`
(T4.3, T4.4, T4.9) and `BeyondL.lean` carry the import in this form. -/
theorem proper_speed_form (c γ v : ℝ) (hc : 0 < c) (h : γ ^ 2 * (1 - v ^ 2 / c ^ 2) = 1) :
    γ ^ 2 = 1 + (γ * v) ^ 2 / c ^ 2 := by
  rw [show (γ * v) ^ 2 / c ^ 2 = γ ^ 2 * (v ^ 2 / c ^ 2) by ring]
  linear_combination h

/-- **SR-L21.** The second route, the glancing meeting (5.5, (5.4)): `m W = m 0 · (1 + κa²)/(1 − κa²)`
with `W = 2a/(1 + κa²)`; the right side is `m 0 · gam κ W`.

* `m`: a body's inertia as a function of its speed, `p = m(|u|) u` (premise V: the meaning of
  inertia, registry 1.5; the direction from S-I).
* `hbal`: the sideways momentum kept in S′ (A3-P, AXIOM A3; A-2, the author's anchor, msg_609),
  for two identical bodies whose sideways velocities reverse (O-GLANCE, OBSERVED); the two
  arguments of `m` are the two speeds in S′ by (2.13).
* `hm`: REG. -/
theorem glancing_inertia (κ : ℝ) (hκ : 0 ≤ κ) (m : ℝ → ℝ) (hm : Continuous m) (a : ℝ)
    (ha : 0 < a) (ha1 : κ * a ^ 2 < 1)
    (hbal : ∀ b : ℝ, 0 < b → κ * (a ^ 2 + b ^ 2) < 1 →
      m (b / Real.sqrt (1 - κ * a ^ 2)) * (b / Real.sqrt (1 - κ * a ^ 2)) =
        m (Real.sqrt ((2 * a / (1 + κ * a ^ 2)) ^ 2 +
              (b * Real.sqrt (1 - κ * a ^ 2) / (1 + κ * a ^ 2)) ^ 2)) *
          (b * Real.sqrt (1 - κ * a ^ 2) / (1 + κ * a ^ 2))) :
    m (2 * a / (1 + κ * a ^ 2)) = m 0 * ((1 + κ * a ^ 2) / (1 - κ * a ^ 2)) := by
  have h0 : 0 < 1 - κ * a ^ 2 := by linarith
  have hs0 : 0 < Real.sqrt (1 - κ * a ^ 2) := Real.sqrt_pos.2 h0
  have hs2 : Real.sqrt (1 - κ * a ^ 2) ^ 2 = 1 - κ * a ^ 2 := Real.sq_sqrt h0.le
  have hp : 0 < 1 + κ * a ^ 2 := by nlinarith [mul_nonneg hκ (sq_nonneg a)]
  have hW : 0 < 2 * a / (1 + κ * a ^ 2) := div_pos (by linarith) hp
  generalize Real.sqrt (1 - κ * a ^ 2) = s at hbal hs0 hs2
  generalize 2 * a / (1 + κ * a ^ 2) = W at hbal hW ⊢
  set F : ℝ → ℝ := fun b => m (b / s) with hFdef
  set G : ℝ → ℝ := fun b =>
    m (Real.sqrt (W ^ 2 + (b * s / (1 + κ * a ^ 2)) ^ 2)) * (s ^ 2 / (1 + κ * a ^ 2)) with hGdef
  have hF : Continuous F := hm.comp (continuous_id.div_const s)
  have hG : Continuous G := by
    refine Continuous.mul (hm.comp ?_) continuous_const
    exact Real.continuous_sqrt.comp (by fun_prop)
  have hev : F =ᶠ[𝓝[>] 0] G := by
    have h1 : ∀ᶠ b in 𝓝 (0 : ℝ), κ * (a ^ 2 + b ^ 2) < 1 := by
      have hc : Continuous (fun b : ℝ => κ * (a ^ 2 + b ^ 2)) := by fun_prop
      have h00 : κ * (a ^ 2 + (0 : ℝ) ^ 2) < 1 := by simpa using ha1
      exact hc.continuousAt.eventually (eventually_lt_nhds h00)
    have h2 : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2] with b hb1 hb2
    have e := hbal b hb2 hb1
    have hbs : b / s ≠ 0 := div_ne_zero hb2.ne' hs0.ne'
    have hp0 := hp.ne'
    have hs00 := hs0.ne'
    have key : (F b - G b) * (b / s) = 0 := by
      simp only [hFdef, hGdef]
      rw [sub_mul, e]
      field_simp
      ring
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exact absurd h hbs
  have hlim : F 0 = G 0 :=
    tendsto_nhds_unique (((hF.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hev)
      ((hG.tendsto 0).mono_left nhdsWithin_le_nhds)
  simp only [hFdef, hGdef, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at hlim
  rw [Real.sqrt_sq hW.le, hs2] at hlim
  rw [hlim]
  have hp0 := hp.ne'
  have h00 := h0.ne'
  field_simp

/-! ## Part 6 of the derivation: the test of the anchor -/

/-- **SR-L22 (first).** The centre of the amount of energy (6.1): the first moment
`Σ H i (x₀ i + u i s)` of bodies moving uniformly between meetings changes at the rate
`Σ H i u i`. With A3-M, `Σ H i u i = P/χ`, which A3-P keeps. -/
theorem centre_of_count {ι : Type*} [Fintype ι] (H x₀ u : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ i, H i * (x₀ i + u i * s)) (∑ i, H i * u i) t := by
  have h : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => H i * (x₀ i + u i * s)) (H i * u i) t := by
    intro i _
    have h' := (((hasDerivAt_id' t).const_mul (u i)).const_add (x₀ i)).const_mul (H i)
    exact h'.congr_deriv (by ring)
  exact HasDerivAt.fun_sum h

/-- **SR-L22 (second).** A meeting at the place `xm` keeps the first moment of the amount of energy.

* `hE`: A3-E at a meeting at one place (AXIOM A3).

Together with SR-L22 (first): (6.0), the centre of the amount of energy of an isolated arrangement
moves uniformly. -/
theorem meeting_keeps_first_moment {ι ι' : Type*} [Fintype ι] [Fintype ι'] (H : ι → ℝ)
    (H' : ι' → ℝ) (xm : ℝ) (hE : ∑ i, H i = ∑ j, H' j) : ∑ i, H i * xm = ∑ j, H' j * xm := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, hE]

/-- **SR-L23 (first).** One frame: for every positive energy function `h`, two bodies can stay
together with energy and momentum kept (momentum `χ · E · h · u`, with `χ` divided out). So the
laws of one frame do not single out an energy function (6.2). -/
theorem one_frame_any_energy_function (h : ℝ → ℝ) (hpos : ∀ s, 0 < h s) (E₁ E₂ u₁ u₂ : ℝ)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    ∃ E₃ u₃ : ℝ, 0 < E₃ ∧ E₃ * h u₃ = E₁ * h u₁ + E₂ * h u₂ ∧
      E₃ * h u₃ * u₃ = E₁ * h u₁ * u₁ + E₂ * h u₂ * u₂ := by
  have hS : 0 < E₁ * h u₁ + E₂ * h u₂ :=
    add_pos (mul_pos hE₁ (hpos u₁)) (mul_pos hE₂ (hpos u₂))
  refine ⟨(E₁ * h u₁ + E₂ * h u₂) / h ((E₁ * h u₁ * u₁ + E₂ * h u₂ * u₂) /
      (E₁ * h u₁ + E₂ * h u₂)), (E₁ * h u₁ * u₁ + E₂ * h u₂ * u₂) / (E₁ * h u₁ + E₂ * h u₂),
    div_pos hS (hpos _), ?_, ?_⟩
  · exact div_mul_cancel₀ _ (hpos _).ne'
  · rw [div_mul_cancel₀ _ (hpos _).ne']
    have hS0 := hS.ne'
    field_simp

/-- **SR-L23 (second).** The model energy function `1 + w²/2` is not SR-L12's `gam κ` for any
`κ > 0`: the test speeds with `w² = 1/(2κ)` and `w² = 1/(4κ)` would need two different `κ`. -/
theorem model_energy_not_gam :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℝ, κ * w ^ 2 < 1 → 1 + w ^ 2 / 2 = gam κ w := by
  rintro ⟨κ, hκ, h⟩
  have q1 : 0 ≤ 1 / (2 * κ) := by positivity
  have q2 : 0 ≤ 1 / (4 * κ) := by positivity
  have e1 : Real.sqrt (1 / (2 * κ)) ^ 2 = 1 / (2 * κ) := Real.sq_sqrt q1
  have e2 : Real.sqrt (1 / (4 * κ)) ^ 2 = 1 / (4 * κ) := Real.sq_sqrt q2
  generalize Real.sqrt (1 / (2 * κ)) = w₁ at e1
  generalize Real.sqrt (1 / (4 * κ)) = w₂ at e2
  have k1 : κ * w₁ ^ 2 = 1 / 2 := by rw [e1]; field_simp
  have k2 : κ * w₂ ^ 2 = 1 / 4 := by rw [e2]; field_simp
  have l1 : κ * w₁ ^ 2 < 1 := by rw [k1]; norm_num
  have l2 : κ * w₂ ^ 2 < 1 := by rw [k2]; norm_num
  have s1 := gam_sq l1
  have s2 := gam_sq l2
  rw [← h w₁ l1, k1] at s1
  rw [← h w₂ l2, k2] at s2
  have hy : w₁ ^ 2 = 2 * w₂ ^ 2 := by
    rw [e1, e2]
    ring
  rw [hy] at s1
  have hy6 : w₂ ^ 2 = 1 / 6 := by nlinarith [s1, s2]
  rw [hy6] at s2
  norm_num at s2

/-- **SR-L23 (third).** The model energy function `1 + w²/2` is not SR-L11's constant. -/
theorem model_energy_not_constant : ¬ ∀ w : ℝ, (1 : ℝ) + w ^ 2 / 2 = 1 + (0 : ℝ) ^ 2 / 2 := by
  intro h
  have h1 := h 1
  norm_num at h1

/-- **SR-L24.** Every frame: the laws fix the ratios of the coefficients (6.3, step 3). With
`a = A/E`, `d = D/E`, the polynomial identity (6.1) with `h = gam κ`, squared and cleared, gives
`a = 1` and `d = −κ v`: velocities compose with the one `κ`.

* `hpoly`: (6.1) with `h = gam κ` (A3-E, A3-P, A3-M held in S and in S′ with the same body
  function, clause A-2 for these laws; O-MERGE for every pair; A-3 not used).
* `ha`: continuity from `a = 1` at `v = 0` (REG).
* `hne`: (6.1) has a meaning. -/
theorem every_frame_fixes_ratio (κ a d v : ℝ) (hκ : 0 < κ) (hv : κ * v ^ 2 < 1) (hv0 : v ≠ 0)
    (ha : 0 < a) (hne : 1 + d * v ≠ 0)
    (hpoly : ∀ u : ℝ, (1 - κ * u ^ 2) * (1 + d * v) ^ 2 =
        (1 - κ * v ^ 2) * ((1 + d * u) ^ 2 - κ * a ^ 2 * (u - v) ^ 2)) :
    a = 1 ∧ d = -κ * v := by
  have h1 := hpoly 1
  have h2 := hpoly (-1)
  have h0 := hpoly 0
  have hv1 : 1 - κ * v ^ 2 ≠ 0 := (show (0 : ℝ) < 1 - κ * v ^ 2 by linarith).ne'
  have hd : d = -κ * a ^ 2 * v := by
    have h3 : (1 - κ * v ^ 2) * (4 * (d + κ * a ^ 2 * v)) = 0 := by
      linear_combination h2 - h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hv1
    · linarith
  have h3 : (1 + d * v) * ((1 + d * v) - (1 - κ * v ^ 2)) = 0 := by
    linear_combination h0 - (1 - κ * v ^ 2) * v * hd
  have h4 : 1 + d * v - (1 - κ * v ^ 2) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hne
    · exact h
  have h5 : κ * v ^ 2 * (a ^ 2 - 1) = 0 := by
    linear_combination -h4 + v * hd
  have hkv : κ * v ^ 2 ≠ 0 := mul_ne_zero hκ.ne' (pow_ne_zero 2 hv0)
  have ha2 : a ^ 2 = 1 := by
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h hkv
    · linarith
  have ha1 : a = 1 := by
    have h6 : (a - 1) * (a + 1) = 0 := by linear_combination ha2
    rcases mul_eq_zero.1 h6 with h | h
    · linarith
    · linarith
  refine ⟨ha1, ?_⟩
  rw [hd, ha1]
  ring

/-- **SR-L25 (first).** One scale on all the coordinates of S′ changes no velocity read in S′
(6.3, step 4). So no balance of energy and momentum can fix it. -/
theorem scale_keeps_velocities (lam X T : ℝ) (hlam : lam ≠ 0) : (lam * X) / (lam * T) = X / T :=
  mul_div_mul_left X T hlam

/-- **SR-L25 (second).** With the scale, the ruler factor is `lam · A` (6.3, step 4): `hSR` needs
`lam = 1`. -/
theorem scaled_ruler (lam A v t x₁ x₂ ℓ₀ : ℝ) (hA : A ≠ 0) (hlam : lam ≠ 0)
    (h₁ : lam * A * (x₁ - v * t) = 0) (h₂ : lam * A * (x₂ - v * t) = ℓ₀) :
    x₂ - x₁ = ℓ₀ / (lam * A) :=
  moving_ruler (lam * A) v t x₁ x₂ ℓ₀ (mul_ne_zero hlam hA) h₁ h₂

/-- **SR-L25 (third).** What closes the scale (6.3, step 5): `lam = 1`.

* `hinv`: the relation read back is the relation with `−v` (A-3: no frame is marked; the author's
  anchor, msg_609).
* `heven`: S-I (registry 1.0 as read, unconfirmed) with A-3.
* `hpos`: REG (the scale is continuous and `1` at `v = 0`). -/
theorem scale_closed_by_unmarked (lam : ℝ → ℝ) (hpos : ∀ v, 0 < lam v)
    (hinv : ∀ v, lam v * lam (-v) = 1) (heven : ∀ v, lam (-v) = lam v) : ∀ v, lam v = 1 := by
  intro v
  have h := hinv v
  rw [heven v] at h
  have hp := hpos v
  have h6 : (lam v - 1) * (lam v + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h6 with h' | h'
  · linarith
  · linarith

/-- **SR-L26.** One Planck's action in every frame would close the scale (6.4): with `Dop` the
factor by which the energy of light moving at `K` along the motion changes, and its frequency on
the clock of S′ changing by `Dop / lam`, `ε′/ν′ = lam · ε/ν`: one constant in both frames exactly
when `lam = 1`. The algebra only; the readings in this line (light at `K`, O-LIGHT; a quantum's
energy read as a body's; the same number of crests; L4) are premises with their own labels and are
not hypotheses here. -/
theorem planck_fixes_scale (lam ε ν Dop : ℝ) (hν : ν ≠ 0) (hD : Dop ≠ 0) (hlam : lam ≠ 0) :
    (Dop * ε) / (Dop * ν / lam) = lam * (ε / ν) := by
  field_simp

/-! ## Axioms -/

#print axioms gam_pos
#print axioms gam_sq
#print axioms gam_zero
#print axioms gam_neg
#print axioms linear_of_same_everywhere
#print axioms reciprocity_of_involution
#print axioms rho_not_identity
#print axioms inverse_condition
#print axioms group_constant
#print axioms coeff_sq
#print axioms coeff_eq_gam
#print axioms no_negative_kappa
#print axioms no_negative_kappa_line
#print axioms compose_inside
#print axioms gam_compose
#print axioms gam_compose_sub
#print axioms moving_clock
#print axioms moving_ruler
#print axioms merge_FE
#print axioms galilean_no_energy_of_motion
#print axioms galilean_excluded
#print axioms energy_function
#print axioms lorentz_energy_meets_balances
#print axioms gam_hasDerivAt
#print axioms gam_mul_hasDerivAt
#print axioms work_identity
#print axioms rest_energy_relation
#print axioms energy_momentum_change_of_frame
#print axioms balance_kept_in_every_frame
#print axioms invariant_speed
#print axioms invariant_speed_only
#print axioms ruler_factor_eq_energy_factor
#print axioms ob4_hypotheses_from_conservation
#print axioms ruler_from_two_integrals_derived
#print axioms derived_premises_nonempty
#print axioms ob4_setting_nonempty
#print axioms headline_hypotheses_jointly_met
#print axioms proper_speed_form
#print axioms glancing_inertia
#print axioms centre_of_count
#print axioms meeting_keeps_first_moment
#print axioms one_frame_any_energy_function
#print axioms model_energy_not_gam
#print axioms model_energy_not_constant
#print axioms every_frame_fixes_ratio
#print axioms scale_keeps_velocities
#print axioms scaled_ruler
#print axioms scale_closed_by_unmarked
#print axioms planck_fixes_scale

end Proofs.SR.FromConservation
