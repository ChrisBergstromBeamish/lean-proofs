import Mathlib
import Proofs.HiddenStaticConstant.Basic

/-!
# PROOF-3 · InverseSquare: the inverse square at every distance, from premise 1 (the file's CS-A21)

Module `Proofs.HiddenStaticConstant.InverseSquare`. Imports Mathlib and
`Proofs.HiddenStaticConstant.Basic` only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The argument of *Curved Space from f · dr*, draft v5.1, appendix CS-A21, with no flux. The
dependence on distance of each point mass's term is left open as `k`, with `D(s) = ∫_s^∞ k`.
- Point 3, the ring sum (`shell_ring_sum`): a thin round shell, its count spread evenly over the
  sphere, adds up its pieces to `(1/(2ar)) ∫_{|r−a|}^{r+a} D(s) s ds`.
- Point 2, premise 1 for a round content: the shell's term at `r` outside it is the same for every
  radius, down to a point.
- Point 4: `ψ(s) = s D(s)` then has `∫_{r−a}^{r+a} ψ = 2a ψ(r)`, so `ψ` is affine
  (`affine_of_shell_mean`).
- Newton's law far away, `s D(s) → 1`, then gives `D(s) = 1/s` and `k(s) = 1/s²` at every
  distance (`inverse_square_from_premise1`, `inverse_square_law`).

The argument holds whichever power `n` of the clock rate a frame's law carries: the shell enters
the additive quantity `1 − f^{n+1}` through `D` alone (the file: "Premise 1 and the addition fix
the dependence on r whichever mass a frame puts into its law").

The counts are complete counts: a shell's count holds every energy of its pieces, their binding
included, each once.

At the centre of a round body (the paper's Section 10, "No Singularity of the Pull at the
Centre", there derived to first order in G):
- `shell_kernel`: with the inverse square, a thin shell's term is `1/max(a, r)`, constant inside
  it, so it gives no gravitational acceleration inside.
- `bodyDeficit_split`, `bodyDeficit_bounded`, `bodyDeficit_hasDerivAt`, `bodyForce_bound`: for a
  round body with a bounded density, in the grid sum, the term at the centre stays bounded, and
  the gravitational acceleration at `r` is `m(r)/r²`, which is at most `K r/3` and goes to zero at
  the centre.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-! ## 1. The ring sum (CS-A21, point 3) -/

/-- The distance from a place at `r` from the centre to the pieces of a round shell of radius `a`
at the angle `θ`. -/
noncomputable def ringDist (r a θ : ℝ) : ℝ := Real.sqrt (r ^ 2 + a ^ 2 - 2 * a * r * Real.cos θ)

theorem ringDist_continuous (r a : ℝ) : Continuous (ringDist r a) := by
  unfold ringDist
  exact Real.continuous_sqrt.comp (by fun_prop)

theorem ring_sq_lower (r a θ : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    (r - a) ^ 2 ≤ r ^ 2 + a ^ 2 - 2 * a * r * Real.cos θ := by
  have := Real.cos_le_one θ
  nlinarith [mul_nonneg ha hr]

theorem ring_sq_upper (r a θ : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    r ^ 2 + a ^ 2 - 2 * a * r * Real.cos θ ≤ (r + a) ^ 2 := by
  have := Real.neg_one_le_cos θ
  nlinarith [mul_nonneg ha hr]

/-- CS-A21, point 3. A thin round shell of radius `a`, its count spread evenly over the sphere: the
ring at the angle `θ` holds the share `½ sin θ dθ`, at the distance `ringDist r a θ`. Its pieces
add up to `(1/(2ar)) ∫_{|r−a|}^{r+a} D(s) s ds`. -/
theorem shell_ring_sum (D : ℝ → ℝ) (r a : ℝ) (ha : 0 < a) (hr : 0 < r) (hne : a ≠ r)
    (hD : ContinuousOn D (Set.Icc |r - a| (r + a))) :
    (1 / 2) * ∫ θ in (0 : ℝ)..π, D (ringDist r a θ) * Real.sin θ =
      (1 / (2 * a * r)) * ∫ s in |r - a|..(r + a), D s * s := by
  have hsq : 0 < (r - a) ^ 2 := by
    have : r - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    positivity
  have hpos : ∀ θ, 0 < r ^ 2 + a ^ 2 - 2 * a * r * Real.cos θ := fun θ =>
    lt_of_lt_of_le hsq (ring_sq_lower r a θ ha.le hr.le)
  have hdpos : ∀ θ, 0 < ringDist r a θ := fun θ => Real.sqrt_pos.mpr (hpos θ)
  have hderiv : ∀ θ ∈ Set.uIcc 0 π,
      HasDerivAt (ringDist r a) (a * r * Real.sin θ / ringDist r a θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => r ^ 2 + a ^ 2 - 2 * a * r * Real.cos x)
        (2 * a * r * Real.sin θ) θ := by
      have := ((Real.hasDerivAt_cos θ).const_mul (2 * a * r)).const_sub (r ^ 2 + a ^ 2)
      convert this using 1; ring
    have h2 := h1.sqrt (hpos θ).ne'
    have hne' : Real.sqrt (r ^ 2 + a ^ 2 - 2 * a * r * Real.cos θ) ≠ 0 :=
      (Real.sqrt_pos.mpr (hpos θ)).ne'
    show HasDerivAt (fun y => Real.sqrt (r ^ 2 + a ^ 2 - 2 * a * r * Real.cos y))
      (a * r * Real.sin θ / Real.sqrt (r ^ 2 + a ^ 2 - 2 * a * r * Real.cos θ)) θ
    convert h2 using 1
    field_simp
  have hcont' : ContinuousOn (fun θ => a * r * Real.sin θ / ringDist r a θ) (Set.uIcc 0 π) := by
    apply ContinuousOn.div (by fun_prop) (ringDist_continuous r a).continuousOn
    intro θ _; exact (hdpos θ).ne'
  have himage : ringDist r a '' Set.uIcc 0 π ⊆ Set.Icc |r - a| (r + a) := by
    rintro _ ⟨θ, _, rfl⟩
    constructor
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (ring_sq_lower r a θ ha.le hr.le)
    · rw [← Real.sqrt_sq (by linarith : 0 ≤ r + a)]
      exact Real.sqrt_le_sqrt (ring_sq_upper r a θ ha.le hr.le)
  have hg : ContinuousOn (fun s => D s * s) (ringDist r a '' Set.uIcc 0 π) :=
    (hD.mul continuousOn_id).mono himage
  have key := intervalIntegral.integral_comp_mul_deriv' hderiv hcont' hg
  have h0 : ringDist r a 0 = |r - a| := by
    simp only [ringDist, Real.cos_zero, mul_one]
    rw [show r ^ 2 + a ^ 2 - 2 * a * r = (r - a) ^ 2 by ring]
    exact Real.sqrt_sq_eq_abs _
  have hπ : ringDist r a π = r + a := by
    simp only [ringDist, Real.cos_pi]
    rw [show r ^ 2 + a ^ 2 - 2 * a * r * (-1) = (r + a) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [h0, hπ] at key
  have hlhs : (∫ θ in (0 : ℝ)..π, ((fun s => D s * s) ∘ ringDist r a) θ *
      (a * r * Real.sin θ / ringDist r a θ)) =
      a * r * ∫ θ in (0 : ℝ)..π, D (ringDist r a θ) * Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    have := (hdpos θ).ne'
    simp only [Function.comp]
    field_simp
  rw [hlhs] at key
  rw [← key]
  field_simp

/-! ## 2. The shell read backwards (CS-A21, point 4) -/

/-- CS-A21, point 4. A function with no jumps on `(0, ∞)` whose mean over every interval
`(r − a, r + a)` inside `(0, ∞)` is its value at the centre is a straight line there. -/
theorem affine_of_shell_mean (ψ : ℝ → ℝ) (hψ : ContinuousOn ψ (Set.Ioi 0))
    (h : ∀ r a, 0 < a → a < r → ∫ s in (r - a)..(r + a), ψ s = 2 * a * ψ r) :
    ∃ α β : ℝ, ∀ s, 0 < s → ψ s = α + β * s := by
  have hint : ∀ x y, 0 < x → 0 < y → IntervalIntegrable ψ MeasureTheory.volume x y := by
    intro x y hx hy
    apply ContinuousOn.intervalIntegrable
    apply hψ.mono
    intro z hz
    simp only [Set.mem_Ioi]
    rcases Set.mem_uIcc.mp hz with hz | hz
    · linarith [hz.1]
    · linarith [hz.1]
  set Φ : ℝ → ℝ := fun x => ∫ s in (1 : ℝ)..x, ψ s with hΦ
  have hΦd : ∀ x, 0 < x → HasDerivAt Φ (ψ x) x := by
    intro x hx
    exact intervalIntegral.integral_hasDerivAt_right (hint 1 x one_pos hx)
      (hψ.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hψ.continuousAt (Ioi_mem_nhds hx))
  have hdiff : ∀ r a, 0 < a → a < r →
      ∫ s in (r - a)..(r + a), ψ s = Φ (r + a) - Φ (r - a) := by
    intro r a ha har
    exact (intervalIntegral.integral_interval_sub_left (hint 1 (r + a) one_pos (by linarith))
      (hint 1 (r - a) one_pos (by linarith))).symm
  -- Step A: ψ is differentiable, with ψ'(r) = (ψ(r+a) − ψ(r−a))/(2a)
  have hψd : ∀ r a, 0 < a → a < r →
      HasDerivAt ψ ((ψ (r + a) - ψ (r - a)) / (2 * a)) r := by
    intro r a ha har
    have hev : (fun x => (Φ (x + a) - Φ (x - a)) / (2 * a)) =ᶠ[𝓝 r] ψ := by
      filter_upwards [Ioi_mem_nhds har] with x hx
      rw [← hdiff x a ha hx, h x a ha hx]
      field_simp
    have hd1 : HasDerivAt (fun x => Φ (x + a)) (ψ (r + a)) r :=
      HasDerivAt.comp_add_const r a (hΦd (r + a) (by linarith))
    have hd2 : HasDerivAt (fun x => Φ (x - a)) (ψ (r - a)) r :=
      HasDerivAt.comp_sub_const r a (hΦd (r - a) (by linarith))
    exact ((hd1.sub hd2).div_const (2 * a)).congr_of_eventuallyEq hev.symm
  have hψd' : ∀ r, 0 < r → HasDerivAt ψ (deriv ψ r) r := fun r hr =>
    (hψd r (r / 2) (by linarith) (by linarith)).differentiableAt.hasDerivAt
  -- Step B: the midpoint equation
  have hmid : ∀ r a, 0 < a → a < r → ψ (r + a) + ψ (r - a) = 2 * ψ r := by
    intro r a ha har
    have hev : (fun b => Φ (r + b) - Φ (r - b)) =ᶠ[𝓝 a] fun b => 2 * b * ψ r := by
      filter_upwards [Ioo_mem_nhds ha har] with b hb
      rw [← hdiff r b hb.1 hb.2, h r b hb.1 hb.2]
    have hd1 : HasDerivAt (fun b => Φ (r + b)) (ψ (r + a)) a :=
      HasDerivAt.comp_const_add r a (hΦd (r + a) (by linarith))
    have hd2 : HasDerivAt (fun b => Φ (r - b)) (-ψ (r - a)) a :=
      HasDerivAt.comp_const_sub r a (hΦd (r - a) (by linarith))
    have hL := (hd1.sub hd2).congr_of_eventuallyEq hev.symm
    have hR : HasDerivAt (fun b => 2 * b * ψ r) (2 * ψ r) a := by
      have := ((hasDerivAt_id' a).const_mul 2).mul_const (ψ r)
      convert this using 1; ring
    have := hL.unique hR
    linarith
  -- Step C: ψ' takes one value on (0, ∞)
  have hconst' : ∀ x y, 0 < x → x < y → deriv ψ x = deriv ψ y := by
    intro x y hx hxy
    set r := (x + y) / 2 with hr
    set a := (y - x) / 2 with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    have har : a < r := by rw [ha, hr]; linarith
    have hrx : r - a = x := by rw [ha, hr]; ring
    have hry : r + a = y := by rw [ha, hr]; ring
    have hev : (fun b => ψ (r + b) + ψ (r - b)) =ᶠ[𝓝 a] fun _ => 2 * ψ r := by
      filter_upwards [Ioo_mem_nhds ha0 har] with b hb
      exact hmid r b hb.1 hb.2
    have hd1 : HasDerivAt (fun b => ψ (r + b)) (deriv ψ (r + a)) a :=
      HasDerivAt.comp_const_add r a (hψd' (r + a) (by linarith))
    have hd2 : HasDerivAt (fun b => ψ (r - b)) (-deriv ψ (r - a)) a :=
      HasDerivAt.comp_const_sub r a (hψd' (r - a) (by linarith))
    have hL := (hd1.add hd2).congr_of_eventuallyEq hev.symm
    have hR : HasDerivAt (fun _ : ℝ => 2 * ψ r) 0 a := hasDerivAt_const a _
    have := hL.unique hR
    rw [hrx, hry] at this
    linarith
  -- Step D: ψ is a straight line
  set β := deriv ψ 1 with hβ
  have hderivβ : ∀ s, 0 < s → deriv ψ s = β := by
    intro s hs
    rcases lt_trichotomy s 1 with h1 | h1 | h1
    · exact hconst' s 1 hs h1
    · rw [h1]
    · exact (hconst' 1 s one_pos h1).symm
  have hχ : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => ψ x - β * x) 0 s := by
    intro s hs
    have := (hψd' s hs).sub ((hasDerivAt_id' s).const_mul β)
    convert this using 1
    rw [hderivβ s hs]; ring
  refine ⟨ψ 1 - β, β, ?_⟩
  intro s hs
  have := IsOpen.is_const_of_deriv_eq_zero (f := fun x => ψ x - β * x) isOpen_Ioi
    isPreconnected_Ioi (fun z hz => (hχ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by simpa using (hχ z hz).deriv) (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr one_pos)
  linarith

/-- CS-A21, points 2 to 4, with Newton's law far away. Premise 1 for a round content: the term of
a thin round shell of radius `a` at the distance `r` outside it (its ring sum) is that of a point
at its centre, `D r`, for every radius `a < r`. With `s D(s) → 1` far away (Newton's law, which
fixes `G`), `D(s) = 1/s` at every distance. -/
theorem inverse_square_from_premise1 (D : ℝ → ℝ) (hD : ContinuousOn D (Set.Ioi 0))
    (hshell : ∀ r a, 0 < a → a < r →
      (1 / 2) * ∫ θ in (0 : ℝ)..π, D (ringDist r a θ) * Real.sin θ = D r)
    (hfar : Tendsto (fun s => s * D s) atTop (𝓝 1)) :
    ∀ s, 0 < s → D s = 1 / s := by
  set ψ : ℝ → ℝ := fun s => s * D s with hψdef
  have hψc : ContinuousOn ψ (Set.Ioi 0) := continuousOn_id.mul hD
  have hmean : ∀ r a, 0 < a → a < r → ∫ s in (r - a)..(r + a), ψ s = 2 * a * ψ r := by
    intro r a ha har
    have hr : 0 < r := ha.trans har
    have habs : |r - a| = r - a := abs_of_pos (by linarith)
    have hDc : ContinuousOn D (Set.Icc |r - a| (r + a)) := by
      apply hD.mono
      intro z hz
      rw [habs] at hz
      simp only [Set.mem_Ioi]; linarith [hz.1]
    have hring := shell_ring_sum D r a ha hr (ne_of_lt har) hDc
    rw [hshell r a ha har, habs] at hring
    have hcongr : ∫ s in (r - a)..(r + a), ψ s = ∫ s in (r - a)..(r + a), D s * s := by
      apply intervalIntegral.integral_congr
      intro s _; simp only [hψdef]; ring
    rw [hcongr]
    have hne : 2 * a * r ≠ 0 := by positivity
    have h2 : ∫ s in (r - a)..(r + a), D s * s = 2 * a * r * D r := by
      rw [hring]; field_simp
    rw [h2]; simp only [hψdef]; ring
  obtain ⟨α, β, hab⟩ := affine_of_shell_mean ψ hψc hmean
  have hev : (fun s => α + β * s) =ᶠ[atTop] ψ := by
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact (hab s hs).symm
  have hlin : Tendsto (fun s => α + β * s) atTop (𝓝 1) := (tendsto_congr' hev).mpr hfar
  have hβ : β = 0 := by
    have h2 : Tendsto (fun s => α + β * (s + 1)) atTop (𝓝 1) :=
      hlin.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    have h3 := h2.sub hlin
    have h4 : (fun s => α + β * (s + 1) - (α + β * s)) = fun _ => β := by
      funext s; ring
    rw [h4, sub_self] at h3
    exact tendsto_nhds_unique tendsto_const_nhds h3
  have hα : α = 1 := by
    rw [hβ] at hlin
    simp only [zero_mul, add_zero] at hlin
    exact tendsto_nhds_unique tendsto_const_nhds hlin
  intro s hs
  have h1 := hab s hs
  rw [hα, hβ] at h1
  simp only [hψdef, zero_mul, add_zero] at h1
  field_simp
  linarith

/-- The inverse square itself: with `D' = −k` (`D(s) = ∫_s^∞ k`), `k(s) = 1/s²` at every
distance. -/
theorem inverse_square_law (D k : ℝ → ℝ) (hD : ContinuousOn D (Set.Ioi 0))
    (hk : ∀ s, 0 < s → HasDerivAt D (-k s) s)
    (hshell : ∀ r a, 0 < a → a < r →
      (1 / 2) * ∫ θ in (0 : ℝ)..π, D (ringDist r a θ) * Real.sin θ = D r)
    (hfar : Tendsto (fun s => s * D s) atTop (𝓝 1)) :
    ∀ s, 0 < s → k s = 1 / s ^ 2 := by
  have hD1 := inverse_square_from_premise1 D hD hshell hfar
  intro s hs
  have hev : D =ᶠ[𝓝 s] fun x => 1 / x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using hD1 x hx
  have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / s ^ 2)) s := by
    have := (hasDerivAt_id' s).inv hs.ne'
    convert this using 1
    · funext x; simp
    · ring
  have h2 := (hk s hs).congr_of_eventuallyEq hev.symm
  have := h2.unique h1
  linarith

/-! ## 3. At the centre of a round body -/

/-- With the inverse square, the term of a thin round shell of radius `a` at the distance `r`
from the centre is `1/max(a, r)`: outside it, that of a point at its centre; inside it, the same
at every place, so that it gives no gravitational acceleration inside. -/
theorem shell_kernel (r a : ℝ) (ha : 0 < a) (hr : 0 < r) (hne : a ≠ r) :
    (1 / 2) * ∫ θ in (0 : ℝ)..π, (1 / ringDist r a θ) * Real.sin θ = 1 / max a r := by
  have h := shell_ring_sum (fun s => 1 / s) r a ha hr hne
    (by
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro z hz
      have : 0 < |r - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      exact (lt_of_lt_of_le this hz.1).ne')
  rw [h]
  have habs0 : 0 < |r - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hle : |r - a| ≤ r + a := by
    rw [abs_le]; constructor <;> linarith
  have hint : ∫ s in |r - a|..(r + a), (fun s : ℝ => 1 / s) s * s = (r + a) - |r - a| := by
    have : ∫ s in |r - a|..(r + a), (fun s : ℝ => 1 / s) s * s =
        ∫ s in |r - a|..(r + a), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      have : 0 < s := lt_of_lt_of_le habs0 hs.1
      simp only; field_simp
    rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hint]
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rw [abs_of_pos (by linarith), max_eq_right h1.le]
    field_simp; ring
  · rw [abs_of_neg (by linarith), max_eq_left h1.le]
    field_simp; ring

/-- The grid sum of a round body made of thin shells, with the count `μ a da` in the shell of
radius `a`, at the distance `r` from the centre (per unit of `(n + 1) G / c²`; first order in G,
as the paper's Section 10 derives the centre). -/
noncomputable def bodyDeficit (μ : ℝ → ℝ) (R r : ℝ) : ℝ := ∫ a in (0 : ℝ)..R, μ a / max a r

theorem bodyDeficit_split (μ : ℝ → ℝ) (R r : ℝ) (hμ : Continuous μ) (hr : 0 < r) (hrR : r ≤ R) :
    bodyDeficit μ R r = (1 / r) * (∫ a in (0 : ℝ)..r, μ a) + ∫ a in r..R, μ a / a := by
  unfold bodyDeficit
  have hcont : ContinuousOn (fun a => μ a / max a r) (Set.uIcc 0 R) := by
    apply ContinuousOn.div hμ.continuousOn (continuous_id.max continuous_const).continuousOn
    intro a _; exact (lt_of_lt_of_le hr (le_max_right a r)).ne'
  have hi1 : IntervalIntegrable (fun a => μ a / max a r) MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hμ.continuousOn (continuous_id.max continuous_const).continuousOn
    intro a _; exact (lt_of_lt_of_le hr (le_max_right a r)).ne'
  have hi2 : IntervalIntegrable (fun a => μ a / max a r) MeasureTheory.volume r R := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div hμ.continuousOn (continuous_id.max continuous_const).continuousOn
    intro a _; exact (lt_of_lt_of_le hr (le_max_right a r)).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le hr.le] at ha
    show μ a / max a r = 1 / r * μ a
    rw [max_eq_right ha.2]; ring
  · apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le hrR] at ha
    show μ a / max a r = μ a / a
    rw [max_eq_left ha.1]

/-- For a round body whose density is bounded, `0 ≤ μ(a) ≤ K a²`, the grid sum stays bounded at
every distance from the centre, `≤ K R²/2`, where a point of the same count has `M/r`, without a
bound. -/
theorem bodyDeficit_bounded (μ : ℝ → ℝ) (R K r : ℝ) (hμ : Continuous μ)
    (hμ0 : ∀ a, 0 ≤ a → 0 ≤ μ a) (hμK : ∀ a, 0 ≤ a → μ a ≤ K * a ^ 2)
    (hr : 0 < r) (hrR : r ≤ R) :
    0 ≤ bodyDeficit μ R r ∧ bodyDeficit μ R r ≤ K * R ^ 2 / 2 := by
  rw [bodyDeficit_split μ R r hμ hr hrR]
  have hi1 : IntervalIntegrable μ MeasureTheory.volume 0 r := hμ.intervalIntegrable 0 r
  have hc2 : ContinuousOn (fun a => μ a / a) (Set.uIcc r R) := by
    apply ContinuousOn.div hμ.continuousOn continuousOn_id
    intro a ha; rw [Set.uIcc_of_le hrR] at ha; exact (lt_of_lt_of_le hr ha.1).ne'
  have hi2 : IntervalIntegrable (fun a => μ a / a) MeasureTheory.volume r R :=
    hc2.intervalIntegrable
  have hm0 : 0 ≤ ∫ a in (0 : ℝ)..r, μ a :=
    intervalIntegral.integral_nonneg hr.le (fun a ha => hμ0 a ha.1)
  have hmK : ∫ a in (0 : ℝ)..r, μ a ≤ K * r ^ 3 / 3 := by
    have hg1 : IntervalIntegrable (fun a : ℝ => K * a ^ 2) MeasureTheory.volume 0 r :=
      (by fun_prop : Continuous fun a : ℝ => K * a ^ 2).intervalIntegrable 0 r
    have := intervalIntegral.integral_mono_on hr.le hi1 hg1 (fun a ha => hμK a ha.1)
    rw [intervalIntegral.integral_const_mul, integral_pow] at this
    linarith
  have hn0 : 0 ≤ ∫ a in r..R, μ a / a :=
    intervalIntegral.integral_nonneg hrR (fun a ha =>
      div_nonneg (hμ0 a (hr.le.trans ha.1)) (hr.le.trans ha.1))
  have hnK : ∫ a in r..R, μ a / a ≤ K * (R ^ 2 - r ^ 2) / 2 := by
    have hg2 : IntervalIntegrable (fun a : ℝ => K * a) MeasureTheory.volume r R :=
      (by fun_prop : Continuous fun a : ℝ => K * a).intervalIntegrable r R
    have := intervalIntegral.integral_mono_on hrR hi2 hg2
      (fun a ha => by
        have ha0 : 0 < a := lt_of_lt_of_le hr ha.1
        show μ a / a ≤ K * a
        rw [div_le_iff₀ ha0]
        have := hμK a ha0.le
        nlinarith)
    rw [intervalIntegral.integral_const_mul, integral_id] at this
    linarith
  have hK : 0 ≤ K := by
    have h1 := hμK r hr.le
    have h2 := hμ0 r hr.le
    have : 0 < r ^ 2 := by positivity
    nlinarith
  constructor
  · have : 0 ≤ (1 / r) * (∫ a in (0 : ℝ)..r, μ a) := mul_nonneg (by positivity) hm0
    linarith
  · have h1 : (1 / r) * (∫ a in (0 : ℝ)..r, μ a) ≤ K * r ^ 2 / 3 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hr]
      nlinarith
    nlinarith [sq_nonneg r]

/-- The gravitational acceleration in the grid sum at `r` inside the body is set by the count
inside `r` alone, `m(r) = ∫_0^r μ`: the derivative of the sum is `−m(r)/r²`. -/
theorem bodyDeficit_hasDerivAt (μ : ℝ → ℝ) (R r : ℝ) (hμ : Continuous μ) (hr : 0 < r)
    (hrR : r < R) :
    HasDerivAt (bodyDeficit μ R) (-(∫ a in (0 : ℝ)..r, μ a) / r ^ 2) r := by
  have hev : (fun x => (1 / x) * (∫ a in (0 : ℝ)..x, μ a) + ∫ a in x..R, μ a / a) =ᶠ[𝓝 r]
      bodyDeficit μ R := by
    filter_upwards [Ioo_mem_nhds hr hrR] with x hx
    exact (bodyDeficit_split μ R x hμ hx.1 hx.2.le).symm
  have hm : HasDerivAt (fun x => ∫ a in (0 : ℝ)..x, μ a) (μ r) r :=
    intervalIntegral.integral_hasDerivAt_right (hμ.intervalIntegrable 0 r)
      (hμ.stronglyMeasurableAtFilter _ _) hμ.continuousAt
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / r ^ 2)) r := by
    have := (hasDerivAt_id' r).inv hr.ne'
    convert this using 1
    · funext x; simp
    · ring
  have hcR : ContinuousOn (fun a => μ a / a) (Set.Ioi 0) :=
    hμ.continuousOn.div continuousOn_id (fun a ha => (ne_of_gt ha))
  have hn : HasDerivAt (fun x => ∫ a in x..R, μ a / a) (-(μ r / r)) r := by
    apply intervalIntegral.integral_hasDerivAt_left
    · apply ContinuousOn.intervalIntegrable
      apply hcR.mono
      intro z hz; rw [Set.uIcc_of_le hrR.le] at hz
      exact lt_of_lt_of_le hr hz.1
    · exact hcR.stronglyMeasurableAtFilter isOpen_Ioi r hr
    · exact hcR.continuousAt (Ioi_mem_nhds hr)
  have h := (hinv.mul hm).add hn
  have h2 := h.congr_of_eventuallyEq hev.symm
  convert h2 using 1
  field_simp
  ring

/-- With a bounded density, `0 ≤ μ(a) ≤ K a²`, the gravitational acceleration of the grid sum at
`r` inside the body, `m(r)/r²`, is at most `K r/3`: it goes to zero at the centre. -/
theorem bodyForce_bound (μ : ℝ → ℝ) (K r : ℝ) (hμ : Continuous μ)
    (hμ0 : ∀ a, 0 ≤ a → 0 ≤ μ a) (hμK : ∀ a, 0 ≤ a → μ a ≤ K * a ^ 2) (hr : 0 < r) :
    0 ≤ (∫ a in (0 : ℝ)..r, μ a) / r ^ 2 ∧ (∫ a in (0 : ℝ)..r, μ a) / r ^ 2 ≤ K * r / 3 := by
  have hm0 : 0 ≤ ∫ a in (0 : ℝ)..r, μ a :=
    intervalIntegral.integral_nonneg hr.le (fun a ha => hμ0 a ha.1)
  have hmK : ∫ a in (0 : ℝ)..r, μ a ≤ K * r ^ 3 / 3 := by
    have hg1 : IntervalIntegrable (fun a : ℝ => K * a ^ 2) MeasureTheory.volume 0 r :=
      (by fun_prop : Continuous fun a : ℝ => K * a ^ 2).intervalIntegrable 0 r
    have := intervalIntegral.integral_mono_on hr.le (hμ.intervalIntegrable 0 r) hg1
      (fun a ha => hμK a ha.1)
    rw [intervalIntegral.integral_const_mul, integral_pow] at this
    linarith
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-! ## Axioms -/

#print axioms ringDist_continuous
#print axioms ring_sq_lower
#print axioms ring_sq_upper
#print axioms shell_ring_sum
#print axioms affine_of_shell_mean
#print axioms inverse_square_from_premise1
#print axioms inverse_square_law
#print axioms shell_kernel
#print axioms bodyDeficit_split
#print axioms bodyDeficit_bounded
#print axioms bodyDeficit_hasDerivAt
#print axioms bodyForce_bound

end Proofs.KnownFalse.HiddenStaticConstant
