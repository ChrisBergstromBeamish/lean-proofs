import Mathlib
import Proofs.HiddenStaticConstant.Basic

/-!
# PROOF-2 · Damage: where the constant does its damage, each place exact

Module `Proofs.HiddenStaticConstant.Damage` (PROOF-2, piece 7). Imports Mathlib and
`Proofs.HiddenStaticConstant.Basic` only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

Every count here is a complete count: the mass equivalent of every energy, the potential
energies included. Where two or more bodies appear, the potential energy between them is an
entry of the count, counted once (the paper's Section 4, "Anything as a point mass"; the file's
CS-A22: `𝓜 = (E₁ + E₂ + U₁₂)/c²`). Where it sits is not derived, so it is kept as a free scalar
(the author, msg_811: "it's acceptable to show that the math holds with any value of k or
f(k)"), and the order at which its place matters is stated exactly (T6.2c).

* 6.1, one metric continued across `L`: T6.1 `continued_minus_one_law`.
* 6.2, deficits that add against rates that multiply: T6.2 `deficits_add_vs_rates_multiply`,
  T6.2a `potential_energy_counted_once`, T6.2b `potential_energy_twice`,
  T6.2c `place_of_potential_energy`, T6.3 `fdr_redshift_higher`, T6.4 `two_body_instances`.
* 6.3, changes at once against changes at the speed of light: `pairForce_antisymm`,
  T6.5 `forces_at_one_moment_add_to_zero`, T6.5a `three_point_forces_add_to_zero`,
  T6.6 `delayed_force_changes_momentum`, T6.6a `delayed_force_with_potential_energy_point`.
-/

open Real Filter Topology

namespace Proofs.KnownFalse.HiddenStaticConstant

/-! ## 6.1 One metric for every observer, continued across `L` -/

/-- T6.1. Inside `L` the squared speeds of the continued law and of the one law differ by
exactly `2 c² (L/r − 1)`, for every count `e` of the free body (its complete count per unit of
its rest energy). -/
theorem continued_minus_one_law (S : Setting) (r e : ℝ) (h0 : 0 < r) (hL : r < S.L) :
    S.c ^ 2 * (e ^ 2 - 1 + S.L / r) - S.c ^ 2 * (e ^ 2 - |1 - S.L / r|) =
      2 * S.c ^ 2 * (S.L / r - 1) := by
  have : 1 < S.L / r := (one_lt_div h0).mpr hL
  rw [abs_of_neg (by linarith)]
  ring

/-! ## 6.2 Deficits that add, against rates that multiply -/

/-- T6.2. For the same two deficits `q₁, q₂` (each `2 G 𝓜_a/(c² s_a)`, with `𝓜_a` the complete
count of its point mass), the product of the rates minus the sum of the deficits is `q₁ q₂`. -/
theorem deficits_add_vs_rates_multiply (q₁ q₂ : ℝ) :
    (1 - q₁) * (1 - q₂) - (1 - q₁ - q₂) = q₁ * q₂ := by ring

/-- The f · dr sum at one place for three point masses — the two bodies and the mass equivalent
of the potential energy between them — with counts `M₁, M₂, MU` at the distances `s₁, s₂, sU`
from that place. -/
noncomputable def sumClock (S : Setting) (M₁ M₂ MU s₁ s₂ sU : ℝ) : ℝ :=
  1 - 2 * S.G * M₁ / (S.c ^ 2 * s₁) - 2 * S.G * M₂ / (S.c ^ 2 * s₂) -
    2 * S.G * MU / (S.c ^ 2 * sU)

/-- T6.2a. The potential energy is counted once, wherever it sits: with any shares `σ₁, σ₂` of
its mass equivalent placed at the bodies and the rest at a third place, the counts add up to the
complete count `(E₁ + E₂ + U₁₂)/c²`. -/
theorem potential_energy_counted_once (S : Setting) (E₁ E₂ U σ₁ σ₂ : ℝ) :
    (E₁ / S.c ^ 2 + σ₁) + (E₂ / S.c ^ 2 + σ₂) + (U / S.c ^ 2 - σ₁ - σ₂) =
      (E₁ + E₂ + U) / S.c ^ 2 := by
  ring

/-- T6.2b. The trap, the potential energy twice (the file's CS-A22, point 3), at the first
order in `a = G/(c² d)`: each body's count times the clock rate the other makes at its place holds
the pair's potential energy `−a m₁ m₂` twice, against the pair's count `m₁ + m₂ − a m₁ m₂`. -/
theorem potential_energy_twice (a m₁ m₂ : ℝ) :
    (m₁ * (1 - a * m₂) + m₂ * (1 - a * m₁)) - (m₁ + m₂ - a * m₁ * m₂) = -(a * m₁ * m₂) := by
  ring

/-- T6.2c. Where the potential energy sits changes the sum at the second order, exactly: moving
a share `σ` of its mass equivalent from the distance `s₁` to the distance `s₂` changes the clock
by `(2 G σ / c²)(1/s₁ − 1/s₂)`; with `|σ|` at most the first-order size `G m₁ m₂/(c² d)` of the
pair's potential energy and `|s₂ − s₁| ≤ d`, the change is at most `q₁ q₂ / 2`, half the product
of the two bodies' deficits `q_a = 2 G m_a/(c² s_a)`. -/
theorem place_of_potential_energy (S : Setting) (M₁ M₂ MU s₁ s₂ sU σ m₁ m₂ d : ℝ)
    (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hd : 0 < d) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hσ : |σ| ≤ S.G * m₁ * m₂ / (S.c ^ 2 * d)) (hs : |s₂ - s₁| ≤ d) :
    sumClock S (M₁ - σ) (M₂ + σ) MU s₁ s₂ sU - sumClock S M₁ M₂ MU s₁ s₂ sU =
      2 * S.G * σ / S.c ^ 2 * (1 / s₁ - 1 / s₂) ∧
    |2 * S.G * σ / S.c ^ 2 * (1 / s₁ - 1 / s₂)| ≤
      (2 * S.G * m₁ / (S.c ^ 2 * s₁)) * (2 * S.G * m₂ / (S.c ^ 2 * s₂)) / 2 := by
  have hc := S.hc
  have hG := S.hG
  constructor
  · unfold sumClock
    field_simp
    ring
  · have e1 : 2 * S.G * σ / S.c ^ 2 * (1 / s₁ - 1 / s₂) =
        (2 * S.G / S.c ^ 2) * σ * ((s₂ - s₁) / (s₁ * s₂)) := by
      field_simp
    have hA : 0 < 2 * S.G / S.c ^ 2 := by positivity
    have hB : 0 < s₁ * s₂ := by positivity
    rw [e1, abs_mul, abs_mul, abs_of_pos hA, abs_div, abs_of_pos hB]
    calc 2 * S.G / S.c ^ 2 * |σ| * (|s₂ - s₁| / (s₁ * s₂))
        ≤ 2 * S.G / S.c ^ 2 * (S.G * m₁ * m₂ / (S.c ^ 2 * d)) * (d / (s₁ * s₂)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hσ hA.le)
            (div_le_div_of_nonneg_right hs hB.le) (by positivity) (by positivity)
      _ = (2 * S.G * m₁ / (S.c ^ 2 * s₁)) * (2 * S.G * m₂ / (S.c ^ 2 * s₂)) / 2 := by
          field_simp

/-- T6.3. For positive deficits with `q₁ + q₂ < 1`, the f · dr redshift is the higher, always. -/
theorem fdr_redshift_higher (q₁ q₂ : ℝ) (h₁ : 0 < q₁) (h₂ : 0 < q₂) (h : q₁ + q₂ < 1) :
    1 / Real.sqrt ((1 - q₁) * (1 - q₂)) - 1 < 1 / Real.sqrt (1 - q₁ - q₂) - 1 := by
  have hx : 0 < 1 - q₁ - q₂ := by linarith
  have hy : 1 - q₁ - q₂ < (1 - q₁) * (1 - q₂) := by nlinarith
  have hsx : 0 < Real.sqrt (1 - q₁ - q₂) := Real.sqrt_pos.mpr hx
  have hs : Real.sqrt (1 - q₁ - q₂) < Real.sqrt ((1 - q₁) * (1 - q₂)) :=
    Real.sqrt_lt_sqrt hx.le hy
  have := one_div_lt_one_div_of_lt hsx hs
  linarith

theorem one_div_sqrt_eq (x : ℝ) : 1 / Real.sqrt x = Real.sqrt (1 / x) := by
  rw [one_div, one_div, Real.sqrt_inv]

/-- T6.4. The file's numbers: the deficits 1/4 and 1/12 (the place 4000 of its two-body
example), `F = 2/3` against `11/16`, redshifts 22.47 and 20.60 percent; the deficits 0.3 and 0.3,
58.1 and 42.9 percent. -/
theorem two_body_instances :
    (1 - (1 / 4 : ℝ) - 1 / 12 = 2 / 3 ∧ (1 - (1 / 4 : ℝ)) * (1 - 1 / 12) = 11 / 16) ∧
    (0.2247 < 1 / Real.sqrt (2 / 3) - 1 ∧ 1 / Real.sqrt (2 / 3) - 1 < 0.2248) ∧
    (0.2060 < 1 / Real.sqrt (11 / 16) - 1 ∧ 1 / Real.sqrt (11 / 16) - 1 < 0.2061) ∧
    (0.581 < 1 / Real.sqrt 0.4 - 1 ∧ 1 / Real.sqrt 0.4 - 1 < 0.582) ∧
    1 / Real.sqrt 0.49 - 1 = 3 / 7 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [one_div_sqrt_eq]
    constructor
    · have : (1.2247 : ℝ) < Real.sqrt (1 / (2 / 3)) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · have : Real.sqrt (1 / (2 / 3)) < (1.2248 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
  · rw [one_div_sqrt_eq]
    constructor
    · have : (1.2060 : ℝ) < Real.sqrt (1 / (11 / 16)) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · have : Real.sqrt (1 / (11 / 16)) < (1.2061 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
  · rw [one_div_sqrt_eq]
    constructor
    · have : (1.581 : ℝ) < Real.sqrt (1 / 0.4) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · have : Real.sqrt (1 / 0.4) < (1.582 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
  · rw [show (0.49 : ℝ) = 0.7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-! ## 6.3 Changes at once, against changes at the speed of light -/

/-- Newton's law for the force on the body at `xa` toward the body at `xb`, with their counts
at one moment. -/
noncomputable def pairForce (G ma mb : ℝ) (xa xb : ℝ × ℝ) : ℝ × ℝ :=
  let D := Real.sqrt ((xb.1 - xa.1) ^ 2 + (xb.2 - xa.2) ^ 2)
  ((G * ma * mb / D ^ 3) * (xb.1 - xa.1), (G * ma * mb / D ^ 3) * (xb.2 - xa.2))

/-- The two forces of one pair at one moment are equal and opposite, for any counts. -/
theorem pairForce_antisymm (G ma mb : ℝ) (xa xb : ℝ × ℝ) :
    pairForce G ma mb xa xb + pairForce G mb ma xb xa = 0 := by
  have hD : Real.sqrt ((xa.1 - xb.1) ^ 2 + (xa.2 - xb.2) ^ 2) =
      Real.sqrt ((xb.1 - xa.1) ^ 2 + (xb.2 - xa.2) ^ 2) := by
    congr 1; ring
  simp only [pairForce, hD, Prod.mk_add_mk, Prod.mk_eq_zero]
  constructor <;> ring

theorem q_eq (d s : ℝ) (hd : 0 < d) :
    (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2) = d ^ 3 / Real.sqrt (d ^ 2 + s ^ 2) ^ 3 := by
  have hD : 0 < Real.sqrt (d ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hbase : 1 + s ^ 2 / d ^ 2 = (Real.sqrt (d ^ 2 + s ^ 2) / d) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  rw [show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  field_simp

/-- T6.5. Body 1 (count `m₁`) at the origin; the other body, count `m₂`, has come apart with no
light into halves of count `m₂/2` at `(d, ±s)`. With the counts at one moment, the forces on the
halves add up to `−K q`, the force on body 1 is `+K q`, and the sum is zero. -/
theorem forces_at_one_moment_add_to_zero (G m₁ m₂ d s : ℝ) (hd : 0 < d) :
    let x₁ : ℝ × ℝ := (0, 0)
    let xa : ℝ × ℝ := (d, s)
    let xb : ℝ × ℝ := (d, -s)
    let K := G * m₁ * m₂ / d ^ 2
    let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
    pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ = (-(K * q), 0) ∧
    pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb = (K * q, 0) ∧
    (pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁) +
      (pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb) = 0 := by
  intro x₁ xa xb K q
  have hD : 0 < Real.sqrt (d ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hq : q = d ^ 3 / Real.sqrt (d ^ 2 + s ^ 2) ^ 3 := q_eq d s hd
  have e1 : (0 - d) ^ 2 + (0 - s) ^ 2 = d ^ 2 + s ^ 2 := by ring
  have e2 : (0 - d) ^ 2 + (0 - -s) ^ 2 = d ^ 2 + s ^ 2 := by ring
  have e3 : (d - 0) ^ 2 + (s - 0) ^ 2 = d ^ 2 + s ^ 2 := by ring
  have e4 : (d - 0) ^ 2 + (-s - 0) ^ 2 = d ^ 2 + s ^ 2 := by ring
  have h1 : pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ = (-(K * q), 0) := by
    simp only [pairForce, xa, xb, x₁, e1, e2, Prod.mk_add_mk, Prod.mk.injEq, K, hq]
    constructor
    · field_simp; ring
    · ring
  have h2 : pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb = (K * q, 0) := by
    simp only [pairForce, xa, xb, x₁, e3, e4, Prod.mk_add_mk, Prod.mk.injEq, K, hq]
    constructor
    · field_simp; ring
    · ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  simp

/-- T6.5a. With any counts — the two bodies and the mass equivalent of the potential energy
between them, at any place — the forces at one moment add up to zero. -/
theorem three_point_forces_add_to_zero (G m₁ m₂ mU : ℝ) (x₁ x₂ xU : ℝ × ℝ) :
    (pairForce G m₁ m₂ x₁ x₂ + pairForce G m₁ mU x₁ xU) +
      (pairForce G m₂ m₁ x₂ x₁ + pairForce G m₂ mU x₂ xU) +
      (pairForce G mU m₁ xU x₁ + pairForce G mU m₂ xU x₂) = 0 := by
  have a := pairForce_antisymm G m₁ m₂ x₁ x₂
  have b := pairForce_antisymm G m₁ mU x₁ xU
  have c := pairForce_antisymm G m₂ mU x₂ xU
  calc (pairForce G m₁ m₂ x₁ x₂ + pairForce G m₁ mU x₁ xU) +
        (pairForce G m₂ m₁ x₂ x₁ + pairForce G m₂ mU x₂ xU) +
        (pairForce G mU m₁ xU x₁ + pairForce G mU m₂ xU x₂)
      = (pairForce G m₁ m₂ x₁ x₂ + pairForce G m₂ m₁ x₂ x₁) +
        (pairForce G m₁ mU x₁ xU + pairForce G mU m₁ xU x₁) +
        (pairForce G m₂ mU x₂ xU + pairForce G mU m₂ xU x₂) := by abel
    _ = 0 := by rw [a, b, c]; simp

/-- T6.6. The force that waited for light: on body 1, from the body as it was before it came
apart, at `(d, 0)`. With it the forces add up to `(K (1 − q), 0)`, which is not zero for `s ≠ 0`:
the momentum of the bodies changes at that rate. -/
theorem delayed_force_changes_momentum (G m₁ m₂ d s : ℝ) (hG : 0 < G) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (hd : 0 < d) (hs : s ≠ 0) :
    let x₁ : ℝ × ℝ := (0, 0)
    let xa : ℝ × ℝ := (d, s)
    let xb : ℝ × ℝ := (d, -s)
    let K := G * m₁ * m₂ / d ^ 2
    let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
    q < 1 ∧
    pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ + pairForce G m₁ m₂ x₁ (d, 0) =
      (K * (1 - q), 0) ∧
    K * (1 - q) ≠ 0 := by
  intro x₁ xa xb K q
  have hq1 : q < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · have : 0 < s ^ 2 / d ^ 2 := by positivity
      linarith
    · norm_num
  have hh := forces_at_one_moment_add_to_zero G m₁ m₂ d s hd
  simp only at hh
  obtain ⟨h1, -, -⟩ := hh
  have h3 : pairForce G m₁ m₂ x₁ (d, 0) = (K, 0) := by
    simp only [pairForce, x₁, K, Prod.mk.injEq]
    rw [show (d - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = d ^ 2 by ring, Real.sqrt_sq hd.le]
    constructor
    · field_simp; ring
    · ring
  refine ⟨hq1, ?_, ?_⟩
  · rw [h1, h3]
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  · have hK : 0 < K := by positivity
    have : 0 < 1 - q := by linarith
    positivity

/-- T6.6a. The same with the mass equivalent of the halves' own potential energy as a point mass
of free count `u` at the midpoint `(d, 0)`, the halves carrying `(m₂ − u)/2` each, so that the
parts still count `m₂` in all: the forces at one moment add up to zero (T6.5a), and with the
force that waited for light they add up to `(G m₁ (m₂ − u)(1 − q)/d², 0)`. -/
theorem delayed_force_with_potential_energy_point (G m₁ m₂ u d s : ℝ) (hd : 0 < d) :
    let x₁ : ℝ × ℝ := (0, 0)
    let xa : ℝ × ℝ := (d, s)
    let xb : ℝ × ℝ := (d, -s)
    let xU : ℝ × ℝ := (d, 0)
    let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
    pairForce G ((m₂ - u) / 2) m₁ xa x₁ + pairForce G ((m₂ - u) / 2) m₁ xb x₁ +
        pairForce G u m₁ xU x₁ + pairForce G m₁ m₂ x₁ (d, 0) =
      (G * m₁ * (m₂ - u) / d ^ 2 * (1 - q), 0) := by
  intro x₁ xa xb xU q
  have hh := forces_at_one_moment_add_to_zero G m₁ (m₂ - u) d s hd
  simp only at hh
  obtain ⟨h1, -, -⟩ := hh
  have hU : pairForce G u m₁ xU x₁ = (-(G * m₁ * u / d ^ 2), 0) := by
    simp only [pairForce, xU, x₁, Prod.mk.injEq]
    rw [show ((0 : ℝ) - d) ^ 2 + ((0 : ℝ) - 0) ^ 2 = d ^ 2 by ring, Real.sqrt_sq hd.le]
    constructor
    · field_simp; ring
    · ring
  have h3 : pairForce G m₁ m₂ x₁ (d, 0) = (G * m₁ * m₂ / d ^ 2, 0) := by
    simp only [pairForce, x₁, Prod.mk.injEq]
    rw [show (d - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = d ^ 2 by ring, Real.sqrt_sq hd.le]
    constructor
    · field_simp; ring
    · ring
  rw [h1, hU, h3]
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-! ## Axioms -/

#print axioms continued_minus_one_law
#print axioms deficits_add_vs_rates_multiply
#print axioms potential_energy_counted_once
#print axioms potential_energy_twice
#print axioms place_of_potential_energy
#print axioms fdr_redshift_higher
#print axioms one_div_sqrt_eq
#print axioms two_body_instances
#print axioms pairForce_antisymm
#print axioms q_eq
#print axioms forces_at_one_moment_add_to_zero
#print axioms three_point_forces_add_to_zero
#print axioms delayed_force_changes_momentum
#print axioms delayed_force_with_potential_energy_point

end Proofs.KnownFalse.HiddenStaticConstant
