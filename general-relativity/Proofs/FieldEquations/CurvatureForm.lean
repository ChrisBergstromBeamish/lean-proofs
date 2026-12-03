import Mathlib
import Proofs.FieldEquations.OneBody

/-!
# FIELD-1 · CurvatureForm: (35), (36) and (37) in the draft's own variables

Module `Proofs.FieldEquations.CurvatureForm` (FIELD-1, piece 2). Imports Mathlib and
`Proofs.FieldEquations.OneBody` (which brings PROOF-1's coordinate definitions and PROOF-2's and
PROOF-3's modules).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The draft *Curved Space from f · dr*, v5.1, section 13, "Einstein's equations, corrected", lines
11 and 12+ to 16+:
* 11 (grey) `C₁ + C₂ + C₃ = (4πG/c⁴)(ε + S)` (35); 12+ "The clocks of f · dr satisfy (35) for any
  arrangement of point masses, as a result; in empty space it is ∇²F = 0 (Section 6, 10e)."
* 8− `K_na + K_nb − C_n = (4πG/c⁴)(ε − S + 2P_n)` (36); 13+ "(36), for each direction n, holds
  around one point mass, for the ruler dℓ = dr/f of f · dr (Section 6, 10f)."; 14+ "For several
  point masses the ruler along the force follows the force at each place (Section 6, 10f)."
* 9− `K₁₂ + K₁₃ + K₂₃ = (8πG/c⁴) ε` (37); 15+ "(37) is zero in empty space around one point mass,
  as here (Section 6, 10g)."; 16+ "Inside a round body the ruler along the radius is that of the
  frame of the calculation at each sphere, with the count inside read in that frame's units; the
  ruler that (37) sets there keeps A's scale in the count (Section 17)."

## Contents

1. General relativity's still equations (35) to (37) for round clocks and rulers, written in the
   draft's curvatures: `GR35`, `GR36r`, `GR36t`, `GR37`. Comparison side: they are premises of no
   result. `round_vacuum_iff` (with sources zero they are `R_μν = 0`), `einstein00_round` ((37)
   is the time-time part of Einstein's tensor), `eq37_of_35_36`.
2. The result satisfies them in empty space around one point mass, as properties:
   `fdr_curvature_form`, `fdr_satisfies_GR_vacuum`; for every clock with the ruler `B = 1/f`,
   `curv35_ruler_one`: `C_r + 2C_θ = F''/2 + F'/r`.
3. Any arrangement of point masses: `lap3_pointSum`, `∇²F = 0` in the grid of the frame of the
   calculation, off the masses.
4. Inside a round body: `sphere_sum_hasDerivAt`, `gr37_interior_ruler` (the ruler (37) sets keeps A's
   scale in the count: `1/B² = 1 − ℓ(r)/r`, `ℓ(r) = (8πG/c⁴)∫₀ʳ ε u² du`), and the f · dr ruler
   equation of CS-A05, `csA05_ruler_root`, `csA05_ruler_outside`.
5. Several point masses, in the draft's own variables: the held rulers (the ruler along the force
   at `f`, the rulers across it unchanged, CS-P15) and the Laplacian on them; `held_vector`,
   `held_lapBeltrami` (`C₁ + C₂ + C₃ = Δ_h f/f = ½∇²F` for any clock), `eq35_any_arrangement`
   (`= 0` for the sum, off the masses, where the force is not zero), `exists_held_region`.
-/

open Filter Topology

namespace Proofs.FieldEquations

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant

/-! ## 1. General relativity's still equations in the draft's curvatures (comparison side) -/

/-- General relativity's (35) for round still clocks and rulers, in the draft's variables:
`C_r + C_θ + C_φ = (4πG/c⁴)(ε + S)`, with `C_φ = C_θ`. Comparison side; never a premise. -/
def GR35 (c G : ℝ) (N N' N'' B B' ε S : ℝ → ℝ) (r : ℝ) : Prop :=
  Cr N N' N'' B B' r + 2 * Cth N N' B r = 4 * Real.pi * G / c ^ 4 * (ε r + S r)

/-- General relativity's (36) along the radius: `K_rθ + K_rφ − C_r = (4πG/c⁴)(ε − S + 2P_r)`. -/
def GR36r (c G : ℝ) (N N' N'' B B' ε S Pr : ℝ → ℝ) (r : ℝ) : Prop :=
  2 * Krth B B' r - Cr N N' N'' B B' r = 4 * Real.pi * G / c ^ 4 * (ε r - S r + 2 * Pr r)

/-- General relativity's (36) across the radius: `K_θr + K_θφ − C_θ = (4πG/c⁴)(ε − S + 2P_θ)`. -/
def GR36t (c G : ℝ) (N N' B B' ε S Pt : ℝ → ℝ) (r : ℝ) : Prop :=
  Krth B B' r + Kthph B r - Cth N N' B r = 4 * Real.pi * G / c ^ 4 * (ε r - S r + 2 * Pt r)

/-- General relativity's (37): `K_rθ + K_rφ + K_θφ = (8πG/c⁴) ε`. -/
def GR37 (c G : ℝ) (B B' ε : ℝ → ℝ) (r : ℝ) : Prop :=
  2 * Krth B B' r + Kthph B r = 8 * Real.pi * G / c ^ 4 * ε r

/-- **CF-1.** With every source zero, general relativity's (35) and (36) for round clocks and
rulers are exactly `R_μν = 0` (PROOF-1's definitions, OB-1). -/
theorem round_vacuum_iff (c : ℝ) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) (hc : c ≠ 0) (x : X4) (hx : x ∈ region r₀) :
    (∀ μ ν, ricci (roundMetric c N B) x μ ν = 0) ↔
      (Cr N N' N'' B B' (x 1) + 2 * Cth N N' B (x 1) = 0 ∧
        2 * Krth B B' (x 1) - Cr N N' N'' B B' (x 1) = 0 ∧
        Krth B B' (x 1) + Kthph B (x 1) - Cth N N' B (x 1) = 0) := by
  obtain ⟨h1, hr, _⟩ := region_facts hD.nonneg hx
  have hN := hD.neN _ h1
  have hB := hD.neB _ h1
  have hR := ricci_round c hD hc x hx
  constructor
  · intro h
    have e0 := h 0 0
    have e1 := h 1 1
    have e2 := h 2 2
    rw [hR] at e0 e1 e2
    simp at e0 e1 e2
    refine ⟨?_, ?_, ?_⟩
    · rcases e0 with (h0 | h0) | h0
      · exact absurd h0 hc
      · exact absurd h0 hN
      · exact h0
    · rcases e1 with h0 | h0
      · exact absurd h0 hB
      · exact h0
    · rcases e2 with h0 | h0
      · exact absurd h0 hr
      · exact h0
  · rintro ⟨z1, z2, z3⟩ μ ν
    rw [hR, z1, z2, z3]
    split_ifs with h
    · subst h
      fin_cases μ <;> simp
    · rfl

/-- **CF-2.** The scalar curvature and the time-time part of Einstein's tensor of round still
clocks and rulers, from PROOF-1's definitions: `R = 2(2K_rθ + K_θφ) − 2(C_r + 2C_θ)` and
`G₀₀ = c²N²(K_rθ + K_rφ + K_θφ)`. So (37) is the time-time part of Einstein's equations. -/
theorem einstein00_round (c : ℝ) {N N' N'' B B' B'' : ℝ → ℝ} {r₀ : ℝ}
    (hD : RoundData N N' N'' B B' B'' r₀) (hc : c ≠ 0) (x : X4) (hx : x ∈ region r₀) :
    scalarCurv (roundMetric c N B) x =
      2 * (2 * Krth B B' (x 1) + Kthph B (x 1)) -
        2 * (Cr N N' N'' B B' (x 1) + 2 * Cth N N' B (x 1)) ∧
    einstein (roundMetric c N B) x 0 0 =
      c ^ 2 * N (x 1) ^ 2 * (2 * Krth B B' (x 1) + Kthph B (x 1)) := by
  obtain ⟨h1, hr, hs⟩ := region_facts hD.nonneg hx
  have hN := hD.neN _ h1
  have hB := hD.neB _ h1
  have hsc : scalarCurv (roundMetric c N B) x =
      2 * (2 * Krth B B' (x 1) + Kthph B (x 1)) -
        2 * (Cr N N' N'' B B' (x 1) + 2 * Cth N N' B (x 1)) := by
    unfold scalarCurv
    rw [metricInv_round c N B x hc hN hB hr hs]
    simp only [ricci_round c hD hc x hx, Matrix.diagonal_apply, Fin.sum_univ_four]
    simp
    field_simp
    ring
  refine ⟨hsc, ?_⟩
  unfold einstein
  rw [hsc, ricci_round c hD hc x hx]
  simp [roundMetric]
  ring

/-- **CF-3.** (37) adds nothing to (35) and (36): `K_rθ + K_rφ + K_θφ` is half the sum of the left
sides of (35), (36) along the radius and twice (36) across it. -/
theorem eq37_of_35_36 (Cr Cth Krth Kthph : ℝ) :
    2 * Krth + Kthph = ((Cr + 2 * Cth) + (2 * Krth - Cr) + 2 * (Krth + Kthph - Cth)) / 2 := by
  ring

/-! ## 2. Around one point mass: the relations are properties of the result -/

/-- **CF-4.** The boxed relations of section 10, step 7, for the f · dr clocks and rulers around one
point mass, outside `L`: `C₁ + C₂ + C₃ = 0`; `K_na + K_nb − C_n = 0` along and across the radius;
`K₁₂ + K₁₃ + K₂₃ = 0`. -/
theorem fdr_curvature_form (S : Setting) (r : ℝ) (hr : S.L < r) :
    Cr (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) r +
        2 * Cth (fdrClock S) (fdrN' S) (fdrB S) r = 0 ∧
    2 * Krth (fdrB S) (fdrB' S) r - Cr (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) r = 0 ∧
    Krth (fdrB S) (fdrB' S) r + Kthph (fdrB S) r - Cth (fdrClock S) (fdrN' S) (fdrB S) r = 0 ∧
    2 * Krth (fdrB S) (fdrB' S) r + Kthph (fdrB S) r = 0 := by
  obtain ⟨e1, e2, e3, e4⟩ := fdr_curvatures S r hr
  rw [e1, e2, e3, e4]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **CF-5.** Around one point mass, in empty space (every source zero), the f · dr clocks and
rulers satisfy general relativity's (35), (36) in both directions and (37). A property of the
result, not an equation that was solved. -/
theorem fdr_satisfies_GR_vacuum (S : Setting) (r : ℝ) (hr : S.L < r) :
    GR35 S.c S.G (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) 0 0 r ∧
    GR36r S.c S.G (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) 0 0 0 r ∧
    GR36t S.c S.G (fdrClock S) (fdrN' S) (fdrB S) (fdrB' S) 0 0 0 r ∧
    GR37 S.c S.G (fdrB S) (fdrB' S) 0 r := by
  obtain ⟨h1, h2, h3, h4⟩ := fdr_curvature_form S r hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold GR35; rw [h1]; simp
  · unfold GR36r; rw [h2]; simp
  · unfold GR36t; rw [h3]; simp
  · unfold GR37; rw [h4]; simp

/-- **CF-6.** For every clock `f` with the ruler `B = 1/f` (OB-4), the sum of the three
curvatures of the clock rate is `C_r + 2C_θ = F''/2 + F'/r = (r²F')'/(2r²)`, with `F = f²`,
`F' = 2ff'`, `F'' = 2(f'² + ff'')`: half the Laplacian of `F` in the radius. -/
theorem curv35_ruler_one (f f' f'' : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0) (hf : f r ≠ 0) :
    Cr f f' f'' (rulerOf f) (rulerOf' f f') r + 2 * Cth f f' (rulerOf f) r =
      (2 * (f' r ^ 2 + f r * f'' r)) / 2 + (2 * f r * f' r) / r := by
  simp only [Cr, Cth, rulerOf, rulerOf']
  field_simp
  ring

/-! ## 3. Any arrangement of point masses: `∇²F = 0` in the grid -/

/-- A point of the grid of the frame of the calculation. -/
abbrev E3 := Fin 3 → ℝ

/-- The distance in that grid. -/
noncomputable def gridDist (x a : E3) : ℝ := Real.sqrt (∑ j, (x j - a j) ^ 2)

/-- The squared distance along the coordinate line `i` through `x`, as a function of `t`. -/
noncomputable def uf (p Q t : ℝ) : ℝ := (t - p) ^ 2 + Q

/-- What the other two coordinates contribute to it. -/
noncomputable def restSq (x a : E3) (i : Fin 3) : ℝ := ∑ j, if j = i then 0 else (x j - a j) ^ 2

theorem line_sq (x a : E3) (i : Fin 3) (t : ℝ) :
    ∑ j, (Function.update x i t j - a j) ^ 2 = uf (a i) (restSq x a i) t := by
  unfold uf restSq
  fin_cases i <;> simp [Fin.sum_univ_three, Function.update_apply] <;> ring

theorem uf_self (x a : E3) (i : Fin 3) : uf (a i) (restSq x a i) (x i) = ∑ j, (x j - a j) ^ 2 := by
  have := line_sq x a i (x i)
  rw [Function.update_eq_self] at this
  exact this.symm

theorem hasDerivAt_uf (p Q t : ℝ) : HasDerivAt (uf p Q) (2 * (t - p)) t := by
  have h := ((hasDerivAt_id' t).sub_const p).fun_pow 2
  have h2 := h.add_const Q
  refine h2.congr_deriv ?_
  simp

/-- The inverse distance along the line. -/
noncomputable def ip (p Q s : ℝ) : ℝ := (Real.sqrt (uf p Q s))⁻¹

theorem hasDerivAt_ip (p Q t : ℝ) (h : 0 < uf p Q t) :
    HasDerivAt (ip p Q) (-(t - p) * ip p Q t ^ 3) t := by
  have hs : 0 < Real.sqrt (uf p Q t) := Real.sqrt_pos.mpr h
  have h1 := ((hasDerivAt_uf p Q t).sqrt h.ne').inv hs.ne'
  convert h1 using 1
  · funext s; simp [ip]
  · simp only [ip]
    field_simp

theorem hasDerivAt_ip' (p Q t : ℝ) (h : 0 < uf p Q t) :
    HasDerivAt (fun s => -(s - p) * ip p Q s ^ 3)
      (-(ip p Q t ^ 3) + 3 * (t - p) ^ 2 * ip p Q t ^ 5) t := by
  have h1 := (((hasDerivAt_id' t).sub_const p).neg).mul ((hasDerivAt_ip p Q t h).fun_pow 3)
  convert h1 using 1
  simp
  ring

/-- The pure second derivative along the coordinate line `i` through `x`. -/
noncomputable def d2 (F : E3 → ℝ) (x : E3) (i : Fin 3) : ℝ :=
  deriv (deriv (fun s => F (Function.update x i s))) (x i)

/-- The Laplacian in the grid of the frame of the calculation: `∇²F = Σᵢ ∂ᵢ∂ᵢF`. -/
noncomputable def lap3 (F : E3 → ℝ) (x : E3) : ℝ := ∑ i, d2 F x i

/-- The clock of an arrangement of point masses, the sum of step 7:
`F(x) = 1 − Σₐ Lₐ/|x − xₐ|`. -/
noncomputable def pointSum {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (x : E3) : ℝ :=
  1 - ∑ a, L a / gridDist x (X a)

theorem deriv2_of_hasDerivAt {φ φ1 : ℝ → ℝ} {s₀ c : ℝ}
    (h1 : ∀ᶠ t in 𝓝 s₀, HasDerivAt φ (φ1 t) t) (h2 : HasDerivAt φ1 c s₀) :
    deriv (deriv φ) s₀ = c := by
  have hev : deriv φ =ᶠ[𝓝 s₀] φ1 := h1.mono fun t ht => ht.deriv
  exact (h2.congr_of_eventuallyEq hev).deriv

theorem gridDist_sq_pos (x a : E3) (h : x ≠ a) : 0 < ∑ j, (x j - a j) ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) ?_
  intro hsum0
  have hsum := hsum0.symm
  apply h
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x k - a k))).mp hsum j
    (Finset.mem_univ j)
  have : x j - a j = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

theorem line_pointSum {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (x : E3) (i : Fin 3)
    (s : ℝ) :
    pointSum L X (Function.update x i s) =
      1 - ∑ a, L a * ip (X a i) (restSq x (X a) i) s := by
  unfold pointSum gridDist ip
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [line_sq, div_eq_mul_inv]

/-- **CF-7.** The clock of any arrangement of point masses has `∇²F = 0` in the grid of the frame
of the calculation, at every place that is not one of the point masses. -/
theorem lap3_pointSum {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (x : E3)
    (hx : ∀ a, x ≠ X a) : lap3 (pointSum L X) x = 0 := by
  have hu : ∀ a i, 0 < uf (X a i) (restSq x (X a) i) (x i) := fun a i => by
    rw [uf_self]; exact gridDist_sq_pos x (X a) (hx a)
  have hd2 : ∀ i, d2 (pointSum L X) x i =
      -∑ a, L a * (-(ip (X a i) (restSq x (X a) i) (x i) ^ 3) +
        3 * (x i - X a i) ^ 2 * ip (X a i) (restSq x (X a) i) (x i) ^ 5) := by
    intro i
    unfold d2
    have hline : (fun s => pointSum L X (Function.update x i s)) =
        fun s => 1 - ∑ a, L a * ip (X a i) (restSq x (X a) i) s :=
      funext fun s => line_pointSum L X x i s
    rw [hline]
    apply deriv2_of_hasDerivAt (φ1 := fun t =>
      -∑ a, L a * (-(t - X a i) * ip (X a i) (restSq x (X a) i) t ^ 3))
    · have hev : ∀ᶠ t in 𝓝 (x i), ∀ a, 0 < uf (X a i) (restSq x (X a) i) t := by
        rw [Filter.eventually_all]
        intro a
        have hc : Continuous (uf (X a i) (restSq x (X a) i)) := by unfold uf; fun_prop
        exact hc.continuousAt.eventually (lt_mem_nhds (hu a i))
      filter_upwards [hev] with t ht
      have := (HasDerivAt.sum (u := Finset.univ) fun a _ =>
        (hasDerivAt_ip (X a i) (restSq x (X a) i) t (ht a)).const_mul (L a)).const_sub 1
      convert this using 1 <;> (try funext s) <;> simp
    · have := (HasDerivAt.sum (u := Finset.univ) fun a _ =>
        (hasDerivAt_ip' (X a i) (restSq x (X a) i) (x i) (hu a i)).const_mul (L a)).neg
      convert this using 1 <;> (try funext s) <;> simp
  unfold lap3
  simp only [hd2]
  rw [Fin.sum_univ_three]
  have key : ∀ a, (-(ip (X a 0) (restSq x (X a) 0) (x 0) ^ 3) +
        3 * (x 0 - X a 0) ^ 2 * ip (X a 0) (restSq x (X a) 0) (x 0) ^ 5) +
      (-(ip (X a 1) (restSq x (X a) 1) (x 1) ^ 3) +
        3 * (x 1 - X a 1) ^ 2 * ip (X a 1) (restSq x (X a) 1) (x 1) ^ 5) +
      (-(ip (X a 2) (restSq x (X a) 2) (x 2) ^ 3) +
        3 * (x 2 - X a 2) ^ 2 * ip (X a 2) (restSq x (X a) 2) (x 2) ^ 5) = 0 := by
    intro a
    have hw : ∀ i, ip (X a i) (restSq x (X a) i) (x i) =
        (Real.sqrt (∑ j, (x j - X a j) ^ 2))⁻¹ :=
      fun i => by unfold ip; rw [uf_self]
    rw [hw 0, hw 1, hw 2]
    have hpos := gridDist_sq_pos x (X a) (hx a)
    have hsq : Real.sqrt (∑ j, (x j - X a j) ^ 2) ^ 2 = ∑ j, (x j - X a j) ^ 2 :=
      Real.sq_sqrt hpos.le
    have hs : 0 < Real.sqrt (∑ j, (x j - X a j) ^ 2) := Real.sqrt_pos.mpr hpos
    rw [Fin.sum_univ_three] at hsq hs
    rw [Fin.sum_univ_three]
    field_simp
    linear_combination (-3 : ℝ) * hsq
  rw [← neg_add, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← mul_add, key, mul_zero, Finset.sum_const_zero, neg_zero]

/-! ## 4. Inside a round body: what (37) sets, and the f · dr ruler equation -/

/-- **CF-8.** For a round ruler `B`, `K_rθ + K_rφ + K_θφ = (1/r²) d/dr [r (1 − 1/B²)]`: the
derivative of `r(1 − 1/B²)` is `r²(2K_rθ + K_θφ)`. -/
theorem sphere_sum_hasDerivAt (B B' : ℝ → ℝ) (r : ℝ) (hr : r ≠ 0) (hB : HasDerivAt B (B' r) r)
    (hB0 : B r ≠ 0) :
    HasDerivAt (fun s => s * (1 - 1 / B s ^ 2)) (r ^ 2 * (2 * Krth B B' r + Kthph B r)) r := by
  have h := (hasDerivAt_id' r).mul (((hB.fun_pow 2).inv (pow_ne_zero 2 hB0)).const_sub 1)
  convert h using 1
  · funext s; simp
  · simp only [Krth, Kthph, Pi.inv_apply]
    field_simp
    ring

/-- **CF-9.** What general relativity's (37) does inside a round body (comparison side). If (37)
holds on `(0, R]` with the energy density `ε`, and the ruler is finite at the centre
(`r(1 − 1/B²)` continuous on `[0, R]`), then `1/B² = 1 − ℓ(r)/r` with
`ℓ(r) = (8πG/c⁴) ∫₀ʳ ε u² du`: the ruler at each sphere is set by the count inside it as one
density for every frame, `ℓ(r) = 2G m(r)/c²` with `m(r) = ∫₀ʳ 4πu² (ε/c²) du`, A's scale in the
count. -/
theorem gr37_interior_ruler (c G R : ℝ) (B B' ε : ℝ → ℝ)
    (hB : ∀ r, 0 < r → r ≤ R → HasDerivAt B (B' r) r) (hB0 : ∀ r, 0 < r → r ≤ R → B r ≠ 0)
    (hε : ContinuousOn ε (Set.Icc 0 R))
    (hcentre : ContinuousOn (fun s => s * (1 - 1 / B s ^ 2)) (Set.Icc 0 R))
    (h37 : ∀ r, 0 < r → r ≤ R → GR37 c G B B' ε r) :
    ∀ r, 0 < r → r ≤ R →
      1 / B r ^ 2 = 1 - (8 * Real.pi * G / c ^ 4 * ∫ u in (0 : ℝ)..r, ε u * u ^ 2) / r := by
  intro r hr hrR
  have hint : IntervalIntegrable (fun u => 8 * Real.pi * G / c ^ 4 * (ε u * u ^ 2))
      MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr.le]
    exact continuousOn_const.mul ((hε.mono (Set.Icc_subset_Icc le_rfl hrR)).mul
      (continuousOn_id.pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
    (hcentre.mono (Set.Icc_subset_Icc le_rfl hrR))
    (fun u hu => by
      have hu0 : 0 < u := hu.1
      have huR : u ≤ R := le_trans hu.2.le hrR
      have h := sphere_sum_hasDerivAt B B' u hu0.ne' (hB u hu0 huR) (hB0 u hu0 huR)
      have h37u := h37 u hu0 huR
      unfold GR37 at h37u
      rw [h37u] at h
      convert h using 1
      ring) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [zero_mul, sub_zero] at hftc
  rw [hftc]
  field_simp
  ring

/-- **CF-10.** The f · dr ruler equation around a round arrangement at rest (CS-A05, from premise 3):
`(ds/dℓ)² + (2sg/c²)(ds/dℓ) = 1`, with `g` the acceleration that holds a frame at rest there. Its
root with `ds/dℓ ≥ 0` is `√(1 + k²) − k`, `k = sg/c²`: the ruler is set by `g`, which the frame
reads with the count as it reads it. -/
theorem csA05_ruler_root (k y : ℝ) (hy : 0 ≤ y) (h : y ^ 2 + 2 * k * y = 1) :
    y = Real.sqrt (1 + k ^ 2) - k := by
  have hsq : (y + k) ^ 2 = 1 + k ^ 2 := by linear_combination h
  have hpos : 0 ≤ y + k := by
    by_contra hneg
    push Not at hneg
    have h1 : y + k = -Real.sqrt (1 + k ^ 2) := by
      have := Real.sqrt_sq_eq_abs (y + k)
      rw [hsq, abs_of_neg hneg] at this
      linarith
    have h2 : |k| < Real.sqrt (1 + k ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg k) (by linarith)
    have h3 : -k ≤ |k| := neg_le_abs k
    linarith
  have := Real.sqrt_sq hpos
  rw [hsq] at this
  linarith

/-- **CF-11.** Outside one body the CS-A05 ruler equation, with `ds/dℓ = f` and the holding
acceleration `g = G(𝓜_enc/f)/s²` of the frame's law with the count it reads, is the clock
relation `f² = 1 − L/s`: the ruler `dℓ = dr/f`. -/
theorem csA05_ruler_outside (S : Setting) (f s : ℝ) (hf : 0 < f) (hs : 0 < s) :
    f ^ 2 + 2 * s * (S.G * (S.M / f) / s ^ 2) / S.c ^ 2 * f = 1 ↔ f ^ 2 = 1 - S.L / s := by
  have hc := S.hc.ne'
  have key : 2 * s * (S.G * (S.M / f) / s ^ 2) / S.c ^ 2 * f = S.L / s := by
    unfold Setting.L
    field_simp
  rw [key]
  constructor <;> intro h <;> linarith

/-! ## 5. Several point masses: the held rulers, and (35) for any arrangement -/

/-- The held rulers at a place, in the grid: along the unit direction `n` of the force a step `dx`
of the grid reads `dx/f` on the held ruler (`h(n, n) = 1/F`); across it the rulers are unchanged
(CS-P15). -/
noncomputable def heldMetric (Fv : ℝ) (n : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + (1 / Fv - 1) • Matrix.vecMulVec n n

noncomputable def heldMetricInv (Fv : ℝ) (n : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + (Fv - 1) • Matrix.vecMulVec n n

theorem vecMulVec_sq (n : E3) (hn : ∑ j, n j ^ 2 = 1) :
    Matrix.vecMulVec n n * Matrix.vecMulVec n n = Matrix.vecMulVec n n := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have : ∑ k, n i * n k * (n k * n j) = n i * n j * ∑ k, n k ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [this, hn, mul_one]

theorem heldMetric_mul_inv (Fv : ℝ) (n : E3) (hF : Fv ≠ 0) (hn : ∑ j, n j ^ 2 = 1) :
    heldMetric Fv n * heldMetricInv Fv n = 1 := by
  unfold heldMetric heldMetricInv
  have hM := vecMulVec_sq n hn
  have hab : (1 / Fv - 1) + (Fv - 1) + (1 / Fv - 1) * (Fv - 1) = 0 := by field_simp; ring
  calc (1 + (1 / Fv - 1) • Matrix.vecMulVec n n) * (1 + (Fv - 1) • Matrix.vecMulVec n n)
      = 1 + ((1 / Fv - 1) + (Fv - 1) + (1 / Fv - 1) * (Fv - 1)) • Matrix.vecMulVec n n := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hM]
        module
    _ = 1 := by rw [hab, zero_smul, add_zero]

theorem heldMetric_inv (Fv : ℝ) (n : E3) (hF : Fv ≠ 0) (hn : ∑ j, n j ^ 2 = 1) :
    (heldMetric Fv n)⁻¹ = heldMetricInv Fv n :=
  Matrix.inv_eq_right_inv (heldMetric_mul_inv Fv n hF hn)

theorem heldMetric_det (Fv : ℝ) (n : E3) (hn : ∑ j, n j ^ 2 = 1) :
    (heldMetric Fv n).det = 1 / Fv := by
  have h : (heldMetric Fv n).det = 1 + (1 / Fv - 1) * ∑ j, n j ^ 2 := by
    unfold heldMetric
    rw [Matrix.det_fin_three]
    simp [Matrix.vecMulVec_apply, Fin.sum_univ_three]
    ring
  rw [h, hn]
  ring

/-- **CF-12.** The vector identity, with no flux: on the held rulers (the ruler along the force at
`f`, the rulers across it unchanged), `√det h · h⁻¹ ∇f = ∇F/2`, for any clock, at every place where
`F > 0` and the gravitational force is not zero (`G = ∇F ≠ 0`, `∇f = ∇F/(2f)`). -/
theorem held_vector (Fv : ℝ) (G : E3) (hF : 0 < Fv) (hG : 0 < ∑ j, G j ^ 2) (i : Fin 3) :
    Real.sqrt (heldMetric Fv (fun j => G j / Real.sqrt (∑ k, G k ^ 2))).det *
      Matrix.mulVec (heldMetric Fv (fun j => G j / Real.sqrt (∑ k, G k ^ 2)))⁻¹
        (fun j => G j / (2 * Real.sqrt Fv)) i = G i / 2 := by
  set s := Real.sqrt (∑ k, G k ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hG
  have hss : s ^ 2 = ∑ k, G k ^ 2 := Real.sq_sqrt hG.le
  have hn : ∑ j, (G j / s) ^ 2 = 1 := by
    simp only [div_pow]
    rw [← Finset.sum_div, ← hss]
    field_simp
  rw [heldMetric_inv Fv _ hF.ne' hn, heldMetric_det Fv _ hn]
  have hf0 : 0 < Real.sqrt Fv := Real.sqrt_pos.mpr hF
  have hff : Real.sqrt Fv ^ 2 = Fv := Real.sq_sqrt hF.le
  rw [Real.sqrt_div' 1 hF.le, Real.sqrt_one]
  unfold heldMetricInv
  have hrow : Matrix.mulVec (1 + (Fv - 1) • Matrix.vecMulVec (fun j => G j / s) fun j => G j / s)
      (fun j => G j / (2 * Real.sqrt Fv)) i =
      G i / (2 * Real.sqrt Fv) +
        (Fv - 1) * ∑ x, G i / s * G x / s * (G x / (2 * Real.sqrt Fv)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> simp [Matrix.one_apply] <;> ring
  rw [hrow]
  have hsum : ∑ x, G i / s * G x / s * (G x / (2 * Real.sqrt Fv)) =
      G i / (2 * Real.sqrt Fv) := by
    have : ∑ x, G i / s * G x / s * (G x / (2 * Real.sqrt Fv)) =
        G i / (s ^ 2 * (2 * Real.sqrt Fv)) * ∑ x, G x ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; field_simp
    rw [this, ← hss]
    field_simp
  rw [hsum]
  field_simp
  rw [hff]
  ring

/-- The derivative along the coordinate line `i` of the grid. -/
noncomputable def pd3 (F : E3 → ℝ) (y : E3) (i : Fin 3) : ℝ :=
  deriv (fun s => F (Function.update y i s)) (y i)

/-- The unit direction of the gravitational force (of `∇F`). -/
noncomputable def forceDir (F : E3 → ℝ) (y : E3) : E3 :=
  fun j => pd3 F y j / Real.sqrt (∑ k, pd3 F y k ^ 2)

/-- The held rulers of the clock `F` in the grid (CS-P15, line 14+): the ruler along the force at
`f`, the rulers across it unchanged. -/
noncomputable def heldRulers (F : E3 → ℝ) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  heldMetric (F y) (forceDir F y)

/-- The Laplacian of `φ` on the rulers `h`, in divergence form (the Laplace–Beltrami operator, a
definition of mathematics): `Δ_h φ = (1/√det h) Σᵢ ∂ᵢ(√det h · (h⁻¹ ∇φ)ᵢ)`. With `φ = f`,
`Δ_h f / f` is the draft's `C₁ + C₂ + C₃` (its section 13: "Along a unit direction n, D_nD_nf/f is
C_n", and `Δ_h f = D_iD^i f`). -/
noncomputable def lapBeltrami (h : E3 → Matrix (Fin 3) (Fin 3) ℝ) (φ : E3 → ℝ) (x : E3) : ℝ :=
  (Real.sqrt (h x).det)⁻¹ *
    ∑ i, pd3 (fun y => Real.sqrt (h y).det * Matrix.mulVec (h y)⁻¹ (fun j => pd3 φ y j) i) x i

theorem eventually_update_mem {W : Set E3} (hW : IsOpen W) {x : E3} (hx : x ∈ W) (i : Fin 3) :
    ∀ᶠ s in 𝓝 (x i), Function.update x i s ∈ W := by
  have hc : Continuous fun s : ℝ => Function.update x i s :=
    continuous_const.update i continuous_id
  have : (fun s : ℝ => Function.update x i s) (x i) ∈ W := by simpa using hx
  exact hc.continuousAt.preimage_mem_nhds (hW.mem_nhds this)

/-- **CF-13.** On the held rulers, for any clock `F`, in any open region where `F > 0` and the
gravitational force is not zero: `Δ_h f = f · ½∇²F`, so `C₁ + C₂ + C₃ = Δ_h f/f = ½∇²F` in the
grid of the frame of the calculation. -/
theorem held_lapBeltrami (F : E3 → ℝ) (gF : E3 → E3) (W : Set E3) (hW : IsOpen W) (x : E3)
    (hx : x ∈ W) (hpos : ∀ y ∈ W, 0 < F y) (hforce : ∀ y ∈ W, 0 < ∑ j, gF y j ^ 2)
    (hline : ∀ y ∈ W, ∀ i, HasDerivAt (fun s => F (Function.update y i s)) (gF y i) (y i)) :
    lapBeltrami (heldRulers F) (fun y => Real.sqrt (F y)) x =
      Real.sqrt (F x) * (lap3 F x / 2) := by
  have hpd : ∀ y ∈ W, ∀ j, pd3 F y j = gF y j := fun y hy j => (hline y hy j).deriv
  have hpdf : ∀ y ∈ W, ∀ j,
      pd3 (fun y => Real.sqrt (F y)) y j = gF y j / (2 * Real.sqrt (F y)) := by
    intro y hy j
    have h := (hline y hy j).sqrt (by rw [Function.update_eq_self]; exact (hpos y hy).ne')
    rw [Function.update_eq_self] at h
    exact h.deriv
  have hV : ∀ y ∈ W, ∀ i, Real.sqrt (heldRulers F y).det *
      Matrix.mulVec (heldRulers F y)⁻¹ (fun j => pd3 (fun y => Real.sqrt (F y)) y j) i =
      gF y i / 2 := by
    intro y hy i
    have hdir : forceDir F y = fun j => gF y j / Real.sqrt (∑ k, gF y k ^ 2) := by
      funext j; simp only [forceDir, hpd y hy]
    have hgr : (fun j => pd3 (fun y => Real.sqrt (F y)) y j) =
        fun j => gF y j / (2 * Real.sqrt (F y)) := funext fun j => hpdf y hy j
    unfold heldRulers
    rw [hdir, hgr]
    exact held_vector (F y) (gF y) (hpos y hy) (hforce y hy) i
  have hout : ∀ i, pd3 (fun y => Real.sqrt (heldRulers F y).det *
      Matrix.mulVec (heldRulers F y)⁻¹ (fun j => pd3 (fun y => Real.sqrt (F y)) y j) i) x i =
      (1 / 2) * deriv (fun s => gF (Function.update x i s) i) (x i) := by
    intro i
    change deriv (fun s => (fun y => Real.sqrt (heldRulers F y).det *
      Matrix.mulVec (heldRulers F y)⁻¹ (fun j => pd3 (fun y => Real.sqrt (F y)) y j) i)
        (Function.update x i s)) (x i) = _
    beta_reduce
    have hev : (fun s => Real.sqrt (heldRulers F (Function.update x i s)).det *
        Matrix.mulVec (heldRulers F (Function.update x i s))⁻¹
          (fun j => pd3 (fun y => Real.sqrt (F y)) (Function.update x i s) j) i) =ᶠ[𝓝 (x i)]
        fun s => (1 / 2) * gF (Function.update x i s) i := by
      filter_upwards [eventually_update_mem hW hx i] with s hs
      rw [hV _ hs i]
      ring
    rw [hev.deriv_eq, deriv_const_mul_field']
  have hd2 : ∀ i, d2 F x i = deriv (fun s => gF (Function.update x i s) i) (x i) := by
    intro i
    unfold d2
    have hev : deriv (fun s => F (Function.update x i s)) =ᶠ[𝓝 (x i)]
        fun t => gF (Function.update x i t) i := by
      filter_upwards [eventually_update_mem hW hx i] with t ht
      have h := hline _ ht i
      simp only [Function.update_idem, Function.update_self] at h
      exact h.deriv
    rw [hev.deriv_eq]
  have hdet : (heldRulers F x).det = 1 / F x := by
    have hn : ∑ j, forceDir F x j ^ 2 = 1 := by
      simp only [forceDir, hpd x hx, div_pow]
      rw [← Finset.sum_div, Real.sq_sqrt (hforce x hx).le]
      exact div_self (hforce x hx).ne'
    exact heldMetric_det (F x) _ hn
  unfold lapBeltrami lap3
  simp only [hout, hd2, ← Finset.mul_sum]
  rw [hdet, Real.sqrt_div' 1 (hpos x hx).le, Real.sqrt_one, one_div, inv_inv]
  ring

/-- The gradient of the sum of step 7 along each grid direction:
`∂ᵢF = Σₐ Lₐ (xᵢ − xₐᵢ)/|x − xₐ|³`. -/
noncomputable def gradPS {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (y : E3) : E3 :=
  fun i => ∑ a, L a * (y i - X a i) / gridDist y (X a) ^ 3

theorem hasDerivAt_line_pointSum {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (y : E3)
    (hy : ∀ a, y ≠ X a) (i : Fin 3) :
    HasDerivAt (fun s => pointSum L X (Function.update y i s)) (gradPS L X y i) (y i) := by
  have hu : ∀ a, 0 < uf (X a i) (restSq y (X a) i) (y i) := fun a => by
    rw [uf_self]; exact gridDist_sq_pos y (X a) (hy a)
  have hline : (fun s => pointSum L X (Function.update y i s)) =
      fun s => 1 - ∑ a, L a * ip (X a i) (restSq y (X a) i) s :=
    funext fun s => line_pointSum L X y i s
  rw [hline]
  have := (HasDerivAt.sum (u := Finset.univ) fun a _ =>
    (hasDerivAt_ip (X a i) (restSq y (X a) i) (y i) (hu a)).const_mul (L a)).const_sub 1
  convert this using 1
  · funext s; rw [Finset.sum_apply]
  · show ∑ a, L a * (y i - X a i) / gridDist y (X a) ^ 3 = _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hw : ip (X a i) (restSq y (X a) i) (y i) = (gridDist y (X a))⁻¹ := by
      unfold ip gridDist; rw [uf_self]
    rw [hw]
    have := Real.sqrt_pos.mpr (gridDist_sq_pos y (X a) (hy a))
    unfold gridDist at this ⊢
    field_simp

/-- **CF-14.** (35) for any arrangement of point masses, as a result, in the draft's own variables
(line 12+): on the held rulers (CS-P15, line 14+) the three curvatures of the clock rate add up to
`C₁ + C₂ + C₃ = Δ_h f / f = ½∇²F = 0` at every place of an open region free of the masses where
`F > 0` and the gravitational force is not zero. In empty space general relativity's (35) has the
right side `(4πG/c⁴)(ε + S) = 0`, so the clocks of f · dr satisfy it there. -/
theorem eq35_any_arrangement {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (W : Set E3)
    (hW : IsOpen W) (hmass : ∀ y ∈ W, ∀ a, y ≠ X a) (hpos : ∀ y ∈ W, 0 < pointSum L X y)
    (hforce : ∀ y ∈ W, 0 < ∑ j, gradPS L X y j ^ 2) (x : E3) (hx : x ∈ W) :
    lapBeltrami (heldRulers (pointSum L X)) (fun y => Real.sqrt (pointSum L X y)) x /
      Real.sqrt (pointSum L X x) = lap3 (pointSum L X) x / 2 ∧
    lapBeltrami (heldRulers (pointSum L X)) (fun y => Real.sqrt (pointSum L X y)) x /
      Real.sqrt (pointSum L X x) = 0 := by
  have h := held_lapBeltrami (pointSum L X) (gradPS L X) W hW x hx hpos hforce
    (fun y hy i => hasDerivAt_line_pointSum L X y (hmass y hy) i)
  have hs := Real.sqrt_pos.mpr (hpos x hx)
  have h1 : lapBeltrami (heldRulers (pointSum L X)) (fun y => Real.sqrt (pointSum L X y)) x /
      Real.sqrt (pointSum L X x) = lap3 (pointSum L X) x / 2 := by
    rw [h]; field_simp
  refine ⟨h1, ?_⟩
  rw [h1, lap3_pointSum L X x (hmass x hx), zero_div]

theorem continuousOn_pointSum {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) :
    ContinuousOn (pointSum L X) {y | ∀ a, y ≠ X a} := by
  have hg : ∀ a, Continuous fun y => gridDist y (X a) := fun a => by
    unfold gridDist; fun_prop
  unfold pointSum
  apply ContinuousOn.sub continuousOn_const
  apply continuousOn_finsetSum
  intro a _
  apply ContinuousOn.div continuousOn_const (hg a).continuousOn
  intro y hy
  exact (Real.sqrt_pos.mpr (gridDist_sq_pos y (X a) (hy a))).ne'

theorem continuousOn_gradPS {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (j : Fin 3) :
    ContinuousOn (fun y => gradPS L X y j) {y | ∀ a, y ≠ X a} := by
  have hg : ∀ a, Continuous fun y => gridDist y (X a) := fun a => by
    unfold gridDist; fun_prop
  unfold gradPS
  apply continuousOn_finsetSum
  intro a _
  apply ContinuousOn.div (by fun_prop) ((hg a).pow 3).continuousOn
  intro y hy
  exact pow_ne_zero 3 (Real.sqrt_pos.mpr (gridDist_sq_pos y (X a) (hy a))).ne'

/-- **CF-15.** The region of CF-14 is not empty: around every place off the masses where `F > 0`
and the gravitational force is not zero there is an open region with those properties. -/
theorem exists_held_region {ι : Type*} [Fintype ι] (L : ι → ℝ) (X : ι → E3) (x : E3)
    (hx : ∀ a, x ≠ X a) (hF : 0 < pointSum L X x) (hg : 0 < ∑ j, gradPS L X x j ^ 2) :
    ∃ W : Set E3, IsOpen W ∧ x ∈ W ∧ (∀ y ∈ W, ∀ a, y ≠ X a) ∧ (∀ y ∈ W, 0 < pointSum L X y) ∧
      ∀ y ∈ W, 0 < ∑ j, gradPS L X y j ^ 2 := by
  set U : Set E3 := {y | ∀ a, y ≠ X a} with hUdef
  have hUo : IsOpen U := by
    have : U = (Set.range X)ᶜ := by
      ext y; simp only [hUdef, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_range, not_exists]
      exact forall_congr' fun a => ne_comm
    rw [this]; exact (Set.finite_range X).isClosed.isOpen_compl
  have hcg : ContinuousOn (fun y => ∑ j, gradPS L X y j ^ 2) U :=
    continuousOn_finsetSum _ fun j _ => (continuousOn_gradPS L X j).pow 2
  have h1 := (continuousOn_pointSum L X).isOpen_inter_preimage hUo (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := hcg.isOpen_inter_preimage hUo (isOpen_Ioi (a := (0 : ℝ)))
  refine ⟨(U ∩ pointSum L X ⁻¹' Set.Ioi 0) ∩ (U ∩ (fun y => ∑ j, gradPS L X y j ^ 2) ⁻¹'
    Set.Ioi 0), h1.inter h2, ⟨⟨hx, hF⟩, ⟨hx, hg⟩⟩, fun y hy => hy.1.1, fun y hy => hy.1.2,
    fun y hy => hy.2.2⟩

/-! ## Axioms -/

#print axioms round_vacuum_iff
#print axioms einstein00_round
#print axioms eq37_of_35_36
#print axioms fdr_curvature_form
#print axioms fdr_satisfies_GR_vacuum
#print axioms curv35_ruler_one
#print axioms line_sq
#print axioms uf_self
#print axioms hasDerivAt_uf
#print axioms hasDerivAt_ip
#print axioms hasDerivAt_ip'
#print axioms deriv2_of_hasDerivAt
#print axioms gridDist_sq_pos
#print axioms line_pointSum
#print axioms lap3_pointSum
#print axioms sphere_sum_hasDerivAt
#print axioms gr37_interior_ruler
#print axioms csA05_ruler_root
#print axioms csA05_ruler_outside
#print axioms vecMulVec_sq
#print axioms heldMetric_mul_inv
#print axioms heldMetric_inv
#print axioms heldMetric_det
#print axioms held_vector
#print axioms eventually_update_mem
#print axioms held_lapBeltrami
#print axioms hasDerivAt_line_pointSum
#print axioms eq35_any_arrangement
#print axioms continuousOn_pointSum
#print axioms continuousOn_gradPS
#print axioms exists_held_region

end Proofs.FieldEquations
