import Mathlib
import Proofs.FieldEquations.SeveralBodies

/-!
# R7 · TwoBodyCount: the readings beside two bodies, against the count of the pair far away

Module `Proofs.FieldEquations.TwoBodyCount` (task R7-Lean, first pass: the minimal chain only).
Imports Mathlib and `Proofs.FieldEquations.SeveralBodies` (for SB-12, `trap_counts_twice`).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

Sources: `DERIVE_R7.md` (R7-4 to R7-6 and Part 4.1); `LEAN_TARGETS_R7.md` (rows L7-23, L7-24,
L7-25, L7-26, L7-40, L7-42); `CHECK_R7.md` (verdict AGREE AFTER CORRECTIONS; findings F-4, F-5,
F-6, F-9, F-13, F-14, and its relabel of L7-39).

## The arrangement, in the documents' words

"Put point masses 𝓜ₐ at the places xₐ, at rest in the frame of the calculation, and do the
calculation in that one frame, with its ruler, scale and clock." (the draft *Curved Space from
f · dr*, v5.1, step 7). Here there are two bodies, at one moment, and A is the far observer.
Nothing in any hypothesis below says that the bodies are held apart (msg_723 to msg_725: neither the
mathematics nor the physics requires a body or a frame at rest).

Symbols. `m₁`, `m₂`: each body's own count, its count read beside it in the units of its
surroundings. `d`: the separation, at first order. `a = G/(c²d)`. `lₐ = 2Gmₐ/c²`. The clock rate
body `b` alone makes at the other body's place is `N_b = √(1 − l_b/d) = √(1 − 2a m_b)`. `s₁`: body
1's own one-body clock at the place of a probe beside it, `√(1 − l₁/R)` (OB-6), with `R` the radius
of the local circles, outside the body's surface and `R ≪ d` (CHECK_R7, F-4).

## The chain, and the headline `two_body_count_headline`

1. **Beside each body (R7-4, tag (a)).** The count of the whole, body 2 and the part (body 1 with a
   probe of rest count `μ`), at first order in `a`, is `m₂ + B₁ − a m₂ B₁` with `B₁ = m₁ + μ s₁`.
   The probe's clock is its entry per unit of rest count: `(1 − a m₂) s₁`, the one-body clock of
   body 1 in the units body 2 makes there (`count_derivs`, `chain_from_count`, L7-23). `1 − a m₂`
   is `N₂` at first order (`one_minus_t_vs_sqrt`, L7-24). So the two readings beside the bodies,
   each own count times the clock rate the other makes there, add up to `m₁ + m₂ − 2a m₁m₂`: the
   potential energy twice (`chain_readings_vs_near`).
2. **Far away (R7-5, tag (a)).** The pair is one point count with the count of the pair,
   `m₁ + m₂ − a m₁m₂` at first order: the potential energy once.
3. **The difference (R7-6, tag (a)).** `a m₁m₂ = Gm₁m₂/(c²d)`, exactly at first order
   (`pair_minus_near_readings`, L7-25; the remainder is of the third order, `pair_near_remainder`).
4. **The published sum (SB-4) on the carried-over rulers (CS-P15): UNTRACED, under test.** Its two
   entries, fixed by its pole beside each body against R7-4's clock, add up to the far length
   `l₁ + l₂ − 2l₁l₂/d`; the count's far length is `l₁ + l₂ − l₁l₂/(2d)`. Two entries at the two
   bodies cannot give both (`published_sum_near_far`, `published_sum_cannot_give_both`, L7-42).
5. **The worked numbers** (`near_far_numbers`, L7-26; `far_place_numbers`, L7-40): 737.03125
   against 724.510 to 724.511, difference 12.520 to 12.521; on the circle `r = 100 000` the clocks
   0.985259375 and 0.985509 to 0.985510.

## The premises, at their labels (the hypotheses of `two_body_count_headline`)

* `hW₁`, `hW₂`. R7-4's chain, tag (a): the count of the whole at first order in `a`. It rests on
  statement 5 (anything inside a closed surface is one point count with its complete count, for a
  body far from it; msg_641, HINT, the label of CHECK_R7 F-5); the count of a probe at rest where
  the clock rate is `f`, `μ f` (A3.2; DERIVED, the paper's Section 4); the count of a pair at first
  order (SB-12, CS-A22; its first order from Newton's law far away, OBSERVED, the anchor of `G`, and
  A3.1); premise 4 (a part in free motion keeps its clocks, rulers and count; CS-P06, DERIVED in the
  draft from CS-P01 and CS-P05). `s₁`, `s₂` enter as the one-body clocks (OB-6: DERIVED, with the
  update premise CS-P14, an input of the documents).
* `hf₁`, `hf₂`. A3.2 (E2 of DERIVE_R7): the probe's clock is its entry in A's count per unit of its
  rest count.
* `he₁`, `he₂`. A3.2: the count of body `a` that A reads beside it is its own count times its entry
  in A's count per unit of own count (CHECK_R7 F-4: `m₁ ∂B₃/∂m₁ = m₁(1 − a m₂)`).
* `hfar`. R7-5, tag (a): far away the pair is one point count with the count of the pair,
  `B = m₁ + m₂ − a m₁m₂ − ½a²m₁m₂(m₁ + m₂)` (SB-12). Statement 5 for a far observer (msg_641, HINT;
  SB-10 `far_total` for a sum of entries), with A3.1, A3.3 and Newton's law far away (OBSERVED,
  anchor); premise 1 at every strength is not used (CHECK_R7 F-5). Its second-order term rests on the
  paper's premise "the count is a power series in the two masses with no other mass in it" (CS-A22,
  for review); every claim here is at first order.
* `hL₁`, `hL₂`. The published sum, `F = 1 − Σₐ Lₐ/|x − xₐ|` (SB-4), on CS-P15's rulers carried over
  to two bodies: UNTRACED (the paper's own label; premise audit rows 12 and 14), the object under
  test. With CS-P15 the rulers across the force are unchanged, so beside body `a` the grid distance
  is the radius of the local circles, `r_a = R`; the sum's pole there, matched to R7-4's clock
  `N_b²(1 − l_a/R)`, gives `Lₐ = N_b² lₐ = (1 − l_b/d) lₐ`. Only the pole is matched: the constant
  terms differ at the order `l₁l₂/d²`, beyond the first order at which R7-4 is derived (CHECK_R7 F-7).
* `hadef`, `hl₁`, `hl₂`: definitions. `hm₁`, `hm₂`, `ham₁`, `ham₂`: the counts are not negative and
  the clock rates `N_b` are real (`2a m_b ≤ 1`); they enter conclusion 1's bound only.

No statement of general relativity is a premise of any theorem in this module.

## What the check corrected, and the comparison side (tag (c), IMPORT; a premise of nothing)

* CHECK_R7 F-13 and the relabel of L7-39. The sum of the readings beside the bodies,
  `m₁N₂ + m₂N₁ = m₁ + m₂ − 2a m₁m₂`, is what general relativity's STATIC two-body solution (Weyl's)
  reads far away for the same readings beside each body and the same separation: "Weyl's static
  solution, whose rods are held apart by its strut" (L7-39, relabelled). In general relativity's
  own account its second share is the strut: a line of empty space between the bodies with an
  excess angle, the count `−Gm₁m₂/(c²d)`, and a stress that carries the force between them. The
  comparison with general relativity made here is with that static solution. For two bodies that
  nothing holds, general relativity's own count holds the potential energy once (Brill and
  Lindquist; the first post-Newtonian energy; IMPORT, comparison side), the same as the count at
  first order in `a`; that agreement decides nothing.
* The premise of general relativity this touches: that the clocks of frames at rest between two
  bodies form a static solution of its equations, which for two bodies in empty space exists only
  with the strut. The documents need no holding force, and in their count nothing is on that line.
  The observation that could decide, for the static solution: the circumference of a small circle
  about the line between the two bodies.
* CHECK_R7 F-14 (a lead, not formalized here): for two bodies that nothing holds the two part in the
  clock far away at the moment the bodies are at rest (the documents' clock reads the count, once;
  general relativity's reads twice in its standard post-Newtonian slicing and `7/3` in harmonic
  labels, and moves with the slicing) and in the curvatures of the clock off the bodies. Not yet
  decided by a named observation.
* CHECK_R7 F-9 (not formalized here; it needs the divergence theorem on a curved space): from R7-4
  and R7-5 alone, the integral of the three curvatures of the clock rate over the space off the
  bodies is `(4πG/c²) Gm₁m₂/(c²d)`, not zero, whatever the rulers between the bodies are.
-/

open Filter Topology

namespace Proofs.FieldEquations

/-! ## 1. The two functions of SB-12 -/

/-- The count of the pair through the second order (SB-12; CS-A22):
`B = m₁ + m₂ − a m₁m₂ − ½a²m₁m₂(m₁ + m₂)`, `a = G/(c²d)`. Read far away (R7-5). -/
noncomputable def pairCount (m₁ m₂ a : ℝ) : ℝ :=
  m₁ + m₂ - a * m₁ * m₂ - a ^ 2 * m₁ * m₂ * (m₁ + m₂) / 2

/-- The two readings beside the bodies: each own count times the clock rate the other body makes at
its place, `m₁N₂ + m₂N₁`, `N_b = √(1 − 2a m_b) = √(1 − l_b/d)` (SB-12's trap; R7-4, R7-6). -/
noncomputable def nearReadings (m₁ m₂ a : ℝ) : ℝ :=
  m₁ * Real.sqrt (1 - 2 * a * m₂) + m₂ * Real.sqrt (1 - 2 * a * m₁)

/-! ## 2. R7-4: beside each body, from the count -/

/-- The two derivatives of the count of the whole, `m₂ + B₁ − a m₂ B₁`, `B₁ = m₁ + μ s` (R7-4,
step 3; tag (a)). In the probe's rest count `μ` it is `(1 − a m₂) s`: the probe's clock (A3.2). In
body 1's own count it is `1 − a m₂`: the units body 2 makes at body 1. Mathematics. -/
theorem count_derivs (m₁ m₂ a s μ₀ : ℝ) :
    HasDerivAt (fun μ => m₂ + (m₁ + μ * s) - a * m₂ * (m₁ + μ * s)) ((1 - a * m₂) * s) μ₀ ∧
    HasDerivAt (fun m => m₂ + (m + μ₀ * s) - a * m₂ * (m + μ₀ * s)) (1 - a * m₂) m₁ := by
  constructor
  · have e : (fun μ => m₂ + (m₁ + μ * s) - a * m₂ * (m₁ + μ * s)) =
        fun μ => (m₂ + m₁ - a * m₂ * m₁) + μ * ((1 - a * m₂) * s) := by
      funext μ; ring
    rw [e]
    exact (((hasDerivAt_id' μ₀).mul_const ((1 - a * m₂) * s)).const_add _).congr_deriv (by ring)
  · have e : (fun m => m₂ + (m + μ₀ * s) - a * m₂ * (m + μ₀ * s)) =
        fun m => (m₂ + μ₀ * s - a * m₂ * (μ₀ * s)) + m * (1 - a * m₂) := by
      funext m; ring
    rw [e]
    exact (((hasDerivAt_id' m₁).mul_const (1 - a * m₂)).const_add _).congr_deriv (by ring)

/-- **L7-23 `chain_from_count`** (R7-4; tag (a)). The function is the count of body 2 and the part
(body 1 with a probe of rest count `μ` where body 1's own clock is `s`), at first order in `a`:
statement 5, the count of a probe, the count of a pair at first order, premise 4. Its derivative in
`μ`, the probe's clock, is `(1 − a m₂) s`; in body 1's own count, `1 − a m₂`. With `s² = 1 − l₁/R`
(OB-6), `F = f² = (1 − a m₂)²(1 − l₁/R)`, and `(1 − a m₂)² = (1 − 2a m₂) + a²m₂²`: `N₂²(1 − l₁/R)`
at first order in `a`, since `2a m₂ = l₂/d`. -/
theorem chain_from_count (m₁ m₂ a s l₁ R μ₀ : ℝ) (hs : s ^ 2 = 1 - l₁ / R) :
    HasDerivAt (fun μ => m₂ + (m₁ + μ * s) - a * m₂ * (m₁ + μ * s)) ((1 - a * m₂) * s) μ₀ ∧
    HasDerivAt (fun m => m₂ + (m + μ₀ * s) - a * m₂ * (m + μ₀ * s)) (1 - a * m₂) m₁ ∧
    ((1 - a * m₂) * s) ^ 2 = (1 - a * m₂) ^ 2 * (1 - l₁ / R) ∧
    (1 - a * m₂) ^ 2 = (1 - 2 * a * m₂) + a ^ 2 * m₂ ^ 2 := by
  obtain ⟨h1, h2⟩ := count_derivs m₁ m₂ a s μ₀
  exact ⟨h1, h2, by rw [mul_pow, hs], by ring⟩

/-- **L7-24 `one_minus_t_vs_sqrt`.** For `t ≤ ½`: `0 ≤ (1 − t) − √(1 − 2t) ≤ 2t²` (the target's
`0 ≤ t` is not needed). With `t = a m₂`: the units `1 − a m₂` that the count gives beside body 1 are
`N₂ = √(1 − 2a m₂)` at first order in `a`. Mathematics. -/
theorem one_minus_t_vs_sqrt (t : ℝ) (h1 : t ≤ 1 / 2) :
    0 ≤ (1 - t) - Real.sqrt (1 - 2 * t) ∧ (1 - t) - Real.sqrt (1 - 2 * t) ≤ 2 * t ^ 2 := by
  have hu0 : 0 ≤ Real.sqrt (1 - 2 * t) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - 2 * t) ^ 2 = 1 - 2 * t := Real.sq_sqrt (by linarith)
  have hp : 0 < (1 - t) + Real.sqrt (1 - 2 * t) := by linarith
  have key : ((1 - t) - Real.sqrt (1 - 2 * t)) * ((1 - t) + Real.sqrt (1 - 2 * t)) = t ^ 2 := by
    have e : ((1 - t) - Real.sqrt (1 - 2 * t)) * ((1 - t) + Real.sqrt (1 - 2 * t)) =
        (1 - t) ^ 2 - Real.sqrt (1 - 2 * t) ^ 2 := by ring
    rw [e, hu2]; ring
  have hdiff : (1 - t) - Real.sqrt (1 - 2 * t) = t ^ 2 / ((1 - t) + Real.sqrt (1 - 2 * t)) := by
    rw [eq_div_iff hp.ne']; exact key
  constructor
  · rw [hdiff]; exact div_nonneg (sq_nonneg t) hp.le
  · rw [hdiff, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ (1 - t) + Real.sqrt (1 - 2 * t) - 1 / 2 by linarith)]

/-- The two readings beside the bodies that the count gives, `m₁(1 − a m₂) + m₂(1 − a m₁)`, add up to
`m₁ + m₂ − 2a m₁m₂`: the potential energy twice. They exceed the readings with the clock rates
`N_b = √(1 − 2a m_b)` by at least 0 and at most `2a²m₁m₂(m₁ + m₂)`: the two agree at first order
in `a` (L7-24 for each body). Mathematics. -/
theorem chain_readings_vs_near (m₁ m₂ a : ℝ) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h₁ : a * m₁ ≤ 1 / 2) (h₂ : a * m₂ ≤ 1 / 2) :
    m₁ * (1 - a * m₂) + m₂ * (1 - a * m₁) = m₁ + m₂ - 2 * a * m₁ * m₂ ∧
    0 ≤ (m₁ * (1 - a * m₂) + m₂ * (1 - a * m₁)) - nearReadings m₁ m₂ a ∧
    (m₁ * (1 - a * m₂) + m₂ * (1 - a * m₁)) - nearReadings m₁ m₂ a ≤
      2 * a ^ 2 * m₁ * m₂ * (m₁ + m₂) := by
  obtain ⟨l1, u1⟩ := one_minus_t_vs_sqrt (a * m₂) h₂
  obtain ⟨l2, u2⟩ := one_minus_t_vs_sqrt (a * m₁) h₁
  rw [← mul_assoc] at l1 u1 l2 u2
  have e : (m₁ * (1 - a * m₂) + m₂ * (1 - a * m₁)) - nearReadings m₁ m₂ a =
      m₁ * ((1 - a * m₂) - Real.sqrt (1 - 2 * a * m₂)) +
        m₂ * ((1 - a * m₁) - Real.sqrt (1 - 2 * a * m₁)) := by
    unfold nearReadings; ring
  refine ⟨by ring, ?_, ?_⟩
  · rw [e]; exact add_nonneg (mul_nonneg hm₁ l1) (mul_nonneg hm₂ l2)
  · rw [e]
    nlinarith [mul_le_mul_of_nonneg_left u1 hm₁, mul_le_mul_of_nonneg_left u2 hm₂]

/-! ## 3. R7-6: the readings beside the bodies against the count far away -/

/-- For `|t| ≤ ¼`: `|(1 − t − t²/2) − √(1 − 2t)| ≤ 2|t|³`. Mathematics. -/
theorem sqrt_third_order (t : ℝ) (ht : |t| ≤ 1 / 4) :
    |(1 - t - t ^ 2 / 2) - Real.sqrt (1 - 2 * t)| ≤ 2 * |t| ^ 3 := by
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  have hu0 : 0 ≤ Real.sqrt (1 - 2 * t) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - 2 * t) ^ 2 = 1 - 2 * t := Real.sq_sqrt (by linarith)
  have hp : 23 / 32 ≤ 1 - t - t ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htu) (show (0 : ℝ) ≤ t + 1 / 4 by linarith)]
  have hpu : 0 < (1 - t - t ^ 2 / 2) + Real.sqrt (1 - 2 * t) := by linarith
  have key : ((1 - t - t ^ 2 / 2) - Real.sqrt (1 - 2 * t)) *
      ((1 - t - t ^ 2 / 2) + Real.sqrt (1 - 2 * t)) = t ^ 3 * (1 + t / 4) := by
    have e : ((1 - t - t ^ 2 / 2) - Real.sqrt (1 - 2 * t)) *
        ((1 - t - t ^ 2 / 2) + Real.sqrt (1 - 2 * t)) =
        (1 - t - t ^ 2 / 2) ^ 2 - Real.sqrt (1 - 2 * t) ^ 2 := by ring
    rw [e, hu2]; ring
  have hdiff : (1 - t - t ^ 2 / 2) - Real.sqrt (1 - 2 * t) =
      t ^ 3 * (1 + t / 4) / ((1 - t - t ^ 2 / 2) + Real.sqrt (1 - 2 * t)) := by
    rw [eq_div_iff hpu.ne']; exact key
  rw [hdiff, abs_div, abs_of_pos hpu, div_le_iff₀ hpu, abs_mul, abs_pow]
  have h1 : |1 + t / 4| ≤ 17 / 16 := by rw [abs_le]; constructor <;> linarith
  have h3 : 0 ≤ |t| ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3,
    mul_le_mul_of_nonneg_left
      (show (23 : ℝ) / 32 ≤ (1 - t - t ^ 2 / 2) + Real.sqrt (1 - 2 * t) by linarith) h3]

/-- The count of the pair less the two readings beside the bodies is `a m₁m₂` with a remainder of
the third order: for `|a m₁|, |a m₂| ≤ ¼`,
`|B − (m₁N₂ + m₂N₁) − a m₁m₂| ≤ 2(|m₁||m₂|³ + |m₂||m₁|³)|a|³`. The terms of the second order cancel.
This is algebra on SB-12's two functions; the readings beside each body are derived at first order
in `a` (R7-4; CHECK_R7 F-6), so only the first order is claimed. Mathematics. -/
theorem pair_near_remainder (m₁ m₂ a : ℝ) (h₁ : |a * m₁| ≤ 1 / 4) (h₂ : |a * m₂| ≤ 1 / 4) :
    |pairCount m₁ m₂ a - nearReadings m₁ m₂ a - a * m₁ * m₂| ≤
      2 * (|m₁| * |m₂| ^ 3 + |m₂| * |m₁| ^ 3) * |a| ^ 3 := by
  have hid : pairCount m₁ m₂ a - nearReadings m₁ m₂ a - a * m₁ * m₂ =
      m₁ * ((1 - a * m₂ - (a * m₂) ^ 2 / 2) - Real.sqrt (1 - 2 * (a * m₂))) +
        m₂ * ((1 - a * m₁ - (a * m₁) ^ 2 / 2) - Real.sqrt (1 - 2 * (a * m₁))) := by
    rw [← mul_assoc 2 a m₂, ← mul_assoc 2 a m₁]
    unfold pairCount nearReadings
    ring
  rw [hid]
  have e1 := sqrt_third_order (a * m₂) h₂
  have e2 := sqrt_third_order (a * m₁) h₁
  calc _ ≤ |m₁ * ((1 - a * m₂ - (a * m₂) ^ 2 / 2) - Real.sqrt (1 - 2 * (a * m₂)))| +
        |m₂ * ((1 - a * m₁ - (a * m₁) ^ 2 / 2) - Real.sqrt (1 - 2 * (a * m₁)))| := abs_add_le _ _
    _ = |m₁| * |(1 - a * m₂ - (a * m₂) ^ 2 / 2) - Real.sqrt (1 - 2 * (a * m₂))| +
        |m₂| * |(1 - a * m₁ - (a * m₁) ^ 2 / 2) - Real.sqrt (1 - 2 * (a * m₁))| := by
          rw [abs_mul, abs_mul]
    _ ≤ |m₁| * (2 * |a * m₂| ^ 3) + |m₂| * (2 * |a * m₁| ^ 3) := by gcongr
    _ = 2 * (|m₁| * |m₂| ^ 3 + |m₂| * |m₁| ^ 3) * |a| ^ 3 := by
          rw [abs_mul a m₂, abs_mul a m₁]; ring

/-- **L7-25 `pair_minus_near_readings`** (R7-6; tag (a)). With SB-12's two functions,
`pair(a) = m₁ + m₂ − a m₁m₂ − ½a²m₁m₂(m₁ + m₂)` and `near(a) = m₁√(1 − 2a m₂) + m₂√(1 − 2a m₁)`:
`pair − near` has the derivative `m₁m₂` at `a = 0`, and `(pair(a) − near(a) − a m₁m₂)/a² → 0`. The
count read far away exceeds the two readings beside the bodies by `a m₁m₂ = Gm₁m₂/(c²d)`, exactly
at first order. -/
theorem pair_minus_near_readings (m₁ m₂ : ℝ) :
    HasDerivAt (fun a => pairCount m₁ m₂ a - nearReadings m₁ m₂ a) (m₁ * m₂) 0 ∧
    Tendsto (fun a => (pairCount m₁ m₂ a - nearReadings m₁ m₂ a - a * m₁ * m₂) / a ^ 2)
      (𝓝 0) (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · exact ((trap_counts_twice m₁ m₂).2.sub (trap_counts_twice m₁ m₂).1).congr_deriv (by ring)
  · have hS : 0 < 4 * (|m₁| + |m₂| + 1) := by positivity
    have hδ : (0 : ℝ) < 1 / (4 * (|m₁| + |m₂| + 1)) := by positivity
    have hlim : Tendsto (fun a : ℝ => 2 * (|m₁| * |m₂| ^ 3 + |m₂| * |m₁| ^ 3) * |a|)
        (𝓝 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0 : ℝ)).const_mul (2 * (|m₁| * |m₂| ^ 3 + |m₂| * |m₁| ^ 3))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with a ha
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ hS] at ha
    have hsm : ∀ m : ℝ, |m| ≤ |m₁| + |m₂| + 1 → |a * m| ≤ 1 / 4 := by
      intro m hm
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg a)]
    have hb := pair_near_remainder m₁ m₂ a (hsm m₁ (by linarith [abs_nonneg m₂]))
      (hsm m₂ (by linarith [abs_nonneg m₁]))
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have hpos : 0 < |a| ^ 2 := pow_pos (abs_pos.mpr ha0) 2
      rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ hpos]
      calc _ ≤ 2 * (|m₁| * |m₂| ^ 3 + |m₂| * |m₁| ^ 3) * |a| ^ 3 := hb
        _ = _ := by ring

/-! ## 4. The published sum on the carried-over rulers (UNTRACED, under test) -/

/-- **L7-42 `published_sum_near_far`.** `(1 − l₂/d) l₁ + (1 − l₁/d) l₂ = l₁ + l₂ − 2l₁l₂/d`: what the
published sum's two entries add up to when each is fixed by its pole beside its body against R7-4's
clock (CS-P15 carried over: `r_a = R`). Against R7-5's far length `l₁ + l₂ − l₁l₂/(2d)` the
difference is `3l₁l₂/(2d)`. For `l₁ = 1000`, `l₂ = 500`, `d = 10 000`: 1400 against 1475. Algebra;
the object tested is CS-P15 carried over (UNTRACED). -/
theorem published_sum_near_far (l₁ l₂ d : ℝ) :
    (1 - l₂ / d) * l₁ + (1 - l₁ / d) * l₂ = l₁ + l₂ - 2 * l₁ * l₂ / d ∧
    (l₁ + l₂ - l₁ * l₂ / (2 * d)) - (l₁ + l₂ - 2 * l₁ * l₂ / d) = 3 * l₁ * l₂ / (2 * d) ∧
    (1 - (500 : ℝ) / 10000) * 1000 + (1 - 1000 / 10000) * 500 = 1400 ∧
    (1000 : ℝ) + 500 - 1000 * 500 / (2 * 10000) = 1475 := by
  refine ⟨by ring, by ring, by norm_num, by norm_num⟩

/-- Two entries at the two bodies, each fixed by its pole beside its body, cannot also give R7-5's
far length: for `l₁, l₂, d ≠ 0`, `(1 − l₂/d) l₁ + (1 − l₁/d) l₂ ≠ l₁ + l₂ − l₁l₂/(2d)`. Algebra; the
object tested is CS-P15 carried over (UNTRACED). -/
theorem published_sum_cannot_give_both (l₁ l₂ d : ℝ) (hd : d ≠ 0) (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) :
    (1 - l₂ / d) * l₁ + (1 - l₁ / d) * l₂ ≠ l₁ + l₂ - l₁ * l₂ / (2 * d) := by
  intro h
  have e : (l₁ + l₂ - l₁ * l₂ / (2 * d)) - ((1 - l₂ / d) * l₁ + (1 - l₁ / d) * l₂) =
      3 * l₁ * l₂ / (2 * d) := by ring
  rw [h, sub_self] at e
  exact div_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero h₁) h₂)
    (mul_ne_zero two_ne_zero hd) e.symm

/-! ## 5. The worked numbers -/

/-- The readings beside the bodies in CS-A22's worked case (`m₁ = 500`, `m₂ = 250`, `a = 10⁻⁴`):
`724.5105 < m₁N₂ + m₂N₁ < 724.510575`. -/
theorem near_bounds :
    724.5105 < nearReadings 500 250 (1 / 10000) ∧ nearReadings 500 250 (1 / 10000) < 724.510575 := by
  have e1 : (1 : ℝ) - 2 * (1 / 10000) * 250 = 19 / 20 := by norm_num
  have e2 : (1 : ℝ) - 2 * (1 / 10000) * 500 = 9 / 10 := by norm_num
  rw [nearReadings, e1, e2]
  have l1 : (0.9746794 : ℝ) < Real.sqrt (19 / 20) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u1 : Real.sqrt (19 / 20) < 0.9746795 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have l2 : (0.9486832 : ℝ) < Real.sqrt (9 / 10) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u2 : Real.sqrt (9 / 10) < 0.9486833 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- **L7-26 `near_far_numbers`.** `m₁ = 500`, `m₂ = 250`, `a = 10⁻⁴` (SB-13): the count of the pair
is 737.03125; the two readings beside the bodies add up to between 724.510 and 724.511; the
difference is between 12.520 and 12.521 (`a m₁m₂ = 12.5`). As lengths, `l₁ = 1000`, `l₂ = 500`,
`d = 10 000`: 1450 beside the bodies, 1475 far away, 25 between. -/
theorem near_far_numbers :
    pairCount 500 250 (1 / 10000) = 737.03125 ∧
    724.510 < nearReadings 500 250 (1 / 10000) ∧ nearReadings 500 250 (1 / 10000) < 724.511 ∧
    12.520 < pairCount 500 250 (1 / 10000) - nearReadings 500 250 (1 / 10000) ∧
    pairCount 500 250 (1 / 10000) - nearReadings 500 250 (1 / 10000) < 12.521 ∧
    (1000 : ℝ) + 500 - 1000 * 500 / 10000 = 1450 ∧
    (1000 : ℝ) + 500 - 1000 * 500 / (2 * 10000) = 1475 ∧
    ((1000 : ℝ) + 500 - 1000 * 500 / (2 * 10000)) - (1000 + 500 - 1000 * 500 / 10000) = 25 := by
  have hp : pairCount 500 250 (1 / 10000) = 737.03125 := by unfold pairCount; norm_num
  obtain ⟨nl, nu⟩ := near_bounds
  refine ⟨hp, by linarith, by linarith, by rw [hp]; linarith, by rw [hp]; linarith,
    by norm_num, by norm_num, by norm_num⟩

/-- **L7-40 `far_place_numbers`.** On the circle `r = 100 000` far away (`G = c = 1`,
`F = 1 − 2B/r`): with the count of the pair, `F = 0.985259375`; with the sum of the readings beside
the bodies (the potential energy twice), `0.985509 < F < 0.985510`. The difference lies between
`2.50 × 10⁻⁴` and `2.51 × 10⁻⁴`; the clock with the count is the slower. -/
theorem far_place_numbers :
    1 - 2 * pairCount 500 250 (1 / 10000) / 100000 = 0.985259375 ∧
    0.985509 < 1 - 2 * nearReadings 500 250 (1 / 10000) / 100000 ∧
    1 - 2 * nearReadings 500 250 (1 / 10000) / 100000 < 0.985510 ∧
    0.000250 < (1 - 2 * nearReadings 500 250 (1 / 10000) / 100000) -
      (1 - 2 * pairCount 500 250 (1 / 10000) / 100000) ∧
    (1 - 2 * nearReadings 500 250 (1 / 10000) / 100000) -
      (1 - 2 * pairCount 500 250 (1 / 10000) / 100000) < 0.000251 := by
  have hp : pairCount 500 250 (1 / 10000) = 737.03125 := by unfold pairCount; norm_num
  obtain ⟨nl, nu⟩ := near_bounds
  rw [hp]
  refine ⟨by norm_num, by linarith, by linarith, by linarith, by linarith⟩

/-! ## 6. The headline -/

/-- **R7 headline `two_body_count_headline`.** Two bodies with own counts `m₁`, `m₂`, and
`a = G/(c²d)`.

Premises (each a named hypothesis; labels in the module's docstring):
`hW₁`, `hW₂`: R7-4's chain, the count of the whole beside each body at first order in `a`, tag (a)
(statement 5, HINT; A3.2; the count of a pair at first order, SB-12; premise 4, CS-P06).
`hf₁`, `hf₂`, `he₁`, `he₂`: A3.2, the clock and the count read beside each body are entries of the
count per unit. `hfar`: R7-5, one point count far away, the count of the pair, tag (a).
`hL₁`, `hL₂`: the published sum (SB-4) on CS-P15's carried-over rulers, its pole beside each body
matched to R7-4's clock: UNTRACED, under test. No statement of general relativity is a premise.

Conclusions:
1. The probe's clock beside each body is the body's one-body clock in the units the other body
   makes there, `fₐ = eₐ sₐ` with `e₁ = 1 − a m₂`, `e₂ = 1 − a m₁` (L7-23). The two readings beside
   the bodies, each own count times the clock rate the other makes there, add up to
   `m₁ + m₂ − 2a m₁m₂`: the potential energy twice. They agree with `m₁N₂ + m₂N₁` to within
   `2a²m₁m₂(m₁ + m₂)` (L7-24), whose first-order coefficient is `−2m₁m₂` (SB-12).
2. The count read far away is `m₁ + m₂ − a m₁m₂` at first order, the potential energy once; it
   differs from that by exactly `−½a²m₁m₂(m₁ + m₂)`.
3. Their difference is `a m₁m₂ = Gm₁m₂/(c²d)`, exactly at first order (L7-25).
4. As lengths (`lₐ = 2Gmₐ/c²`): the readings beside the bodies give `l₁ + l₂ − l₁l₂/d`, the count
   far away `l₁ + l₂ − l₁l₂/(2d)`, and the published sum on the carried-over rulers
   `l₁ + l₂ − 2l₁l₂/d`, short of the count's by `3l₁l₂/(2d)`: its two entries cannot give both
   (L7-42).
5. The worked numbers: 737.03125 against 724.510 to 724.511, difference 12.520 to 12.521; on the
   circle `r = 100 000` the clocks 0.985259375 and 0.985509 to 0.985510 (L7-26, L7-40).

Comparison side (IMPORT, tag (c); a premise of nothing): `m₁ + m₂ − 2a m₁m₂` is what general
relativity's STATIC two-body solution (Weyl's) reads far away for the same readings beside each body
and the same separation; in its own account the second share is the strut that holds the bodies
apart (CHECK_R7 F-13; L7-39 relabelled). For two bodies that nothing holds, general relativity's own
count holds the potential energy once (Brill and Lindquist). -/
theorem two_body_count_headline
    (G c d m₁ m₂ a s₁ s₂ : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (hadef : a = G / (c ^ 2 * d))
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (ham₁ : a * m₁ ≤ 1 / 2) (ham₂ : a * m₂ ≤ 1 / 2)
    (W₁ W₂ : ℝ → ℝ → ℝ)
    (hW₁ : ∀ m μ, W₁ m μ = m₂ + (m + μ * s₁) - a * m₂ * (m + μ * s₁))
    (hW₂ : ∀ m μ, W₂ m μ = m₁ + (m + μ * s₂) - a * m₁ * (m + μ * s₂))
    (f₁ f₂ e₁ e₂ : ℝ)
    (hf₁ : HasDerivAt (W₁ m₁) f₁ 0) (hf₂ : HasDerivAt (W₂ m₂) f₂ 0)
    (he₁ : HasDerivAt (fun m => W₁ m 0) e₁ m₁) (he₂ : HasDerivAt (fun m => W₂ m 0) e₂ m₂)
    (Bfar : ℝ) (hfar : Bfar = pairCount m₁ m₂ a)
    (l₁ l₂ L₁ L₂ : ℝ) (hl₁ : l₁ = 2 * G * m₁ / c ^ 2) (hl₂ : l₂ = 2 * G * m₂ / c ^ 2)
    (hL₁ : L₁ = (1 - l₂ / d) * l₁) (hL₂ : L₂ = (1 - l₁ / d) * l₂) :
    -- 1. beside each body (R7-4): the potential energy twice
    (f₁ = e₁ * s₁ ∧ e₁ = 1 - a * m₂ ∧ f₂ = e₂ * s₂ ∧ e₂ = 1 - a * m₁) ∧
    (m₁ * e₁ + m₂ * e₂ = m₁ + m₂ - 2 * a * m₁ * m₂ ∧
      0 ≤ (m₁ * e₁ + m₂ * e₂) - nearReadings m₁ m₂ a ∧
      (m₁ * e₁ + m₂ * e₂) - nearReadings m₁ m₂ a ≤ 2 * a ^ 2 * m₁ * m₂ * (m₁ + m₂) ∧
      HasDerivAt (nearReadings m₁ m₂) (-2 * (m₁ * m₂)) 0) ∧
    -- 2. far away (R7-5): the potential energy once
    (Bfar - (m₁ + m₂ - a * m₁ * m₂) = -(a ^ 2 * m₁ * m₂ * (m₁ + m₂) / 2) ∧
      HasDerivAt (pairCount m₁ m₂) (-(m₁ * m₂)) 0) ∧
    -- 3. the difference (R7-6): `a m₁m₂ = Gm₁m₂/(c²d)`, exactly at first order
    (Bfar - (m₁ * e₁ + m₂ * e₂) = a * m₁ * m₂ - a ^ 2 * m₁ * m₂ * (m₁ + m₂) / 2 ∧
      a * m₁ * m₂ = G * m₁ * m₂ / (c ^ 2 * d) ∧
      HasDerivAt (fun b => pairCount m₁ m₂ b - nearReadings m₁ m₂ b) (m₁ * m₂) 0 ∧
      Tendsto (fun b => (pairCount m₁ m₂ b - nearReadings m₁ m₂ b - b * m₁ * m₂) / b ^ 2)
        (𝓝 0) (𝓝 0)) ∧
    -- 4. lengths; the published sum on the carried-over rulers (UNTRACED, under test)
    (2 * G * (m₁ * e₁ + m₂ * e₂) / c ^ 2 = l₁ + l₂ - l₁ * l₂ / d ∧
      2 * G * (m₁ + m₂ - a * m₁ * m₂) / c ^ 2 = l₁ + l₂ - l₁ * l₂ / (2 * d) ∧
      L₁ + L₂ = l₁ + l₂ - 2 * l₁ * l₂ / d ∧
      (l₁ + l₂ - l₁ * l₂ / (2 * d)) - (L₁ + L₂) = 3 * l₁ * l₂ / (2 * d) ∧
      (l₁ ≠ 0 → l₂ ≠ 0 → L₁ + L₂ ≠ l₁ + l₂ - l₁ * l₂ / (2 * d))) ∧
    -- 5. the worked numbers
    (pairCount 500 250 (1 / 10000) = 737.03125 ∧
      724.510 < nearReadings 500 250 (1 / 10000) ∧ nearReadings 500 250 (1 / 10000) < 724.511 ∧
      12.520 < pairCount 500 250 (1 / 10000) - nearReadings 500 250 (1 / 10000) ∧
      pairCount 500 250 (1 / 10000) - nearReadings 500 250 (1 / 10000) < 12.521 ∧
      1 - 2 * pairCount 500 250 (1 / 10000) / 100000 = 0.985259375 ∧
      0.985509 < 1 - 2 * nearReadings 500 250 (1 / 10000) / 100000 ∧
      1 - 2 * nearReadings 500 250 (1 / 10000) / 100000 < 0.985510) := by
  -- R7-4's chain: the clock and the count read beside each body
  have hW₁μ : W₁ m₁ = fun μ => m₂ + (m₁ + μ * s₁) - a * m₂ * (m₁ + μ * s₁) := funext (hW₁ m₁)
  have hW₂μ : W₂ m₂ = fun μ => m₁ + (m₂ + μ * s₂) - a * m₁ * (m₂ + μ * s₂) := funext (hW₂ m₂)
  have hW₁m : (fun m => W₁ m 0) = fun m => m₂ + (m + 0 * s₁) - a * m₂ * (m + 0 * s₁) :=
    funext fun m => hW₁ m 0
  have hW₂m : (fun m => W₂ m 0) = fun m => m₁ + (m + 0 * s₂) - a * m₁ * (m + 0 * s₂) :=
    funext fun m => hW₂ m 0
  rw [hW₁μ] at hf₁
  rw [hW₂μ] at hf₂
  rw [hW₁m] at he₁
  rw [hW₂m] at he₂
  have cf₁ : f₁ = (1 - a * m₂) * s₁ := hf₁.unique (count_derivs m₁ m₂ a s₁ 0).1
  have cf₂ : f₂ = (1 - a * m₁) * s₂ := hf₂.unique (count_derivs m₂ m₁ a s₂ 0).1
  have ce₁ : e₁ = 1 - a * m₂ := he₁.unique (count_derivs m₁ m₂ a s₁ 0).2
  have ce₂ : e₂ = 1 - a * m₁ := he₂.unique (count_derivs m₂ m₁ a s₂ 0).2
  obtain ⟨_, n1, n2⟩ := chain_readings_vs_near m₁ m₂ a hm₁ hm₂ ham₁ ham₂
  obtain ⟨pd, plim⟩ := pair_minus_near_readings m₁ m₂
  obtain ⟨N1, N2, N3, N4, N5, -, -, -⟩ := near_far_numbers
  obtain ⟨P1, P2, P3, -, -⟩ := far_place_numbers
  subst hfar
  refine ⟨⟨by rw [cf₁, ce₁], ce₁, by rw [cf₂, ce₂], ce₂⟩,
    ⟨by rw [ce₁, ce₂]; ring, by rw [ce₁, ce₂]; exact n1, by rw [ce₁, ce₂]; exact n2,
      (trap_counts_twice m₁ m₂).1⟩,
    ⟨by unfold pairCount; ring, (trap_counts_twice m₁ m₂).2⟩,
    ⟨by rw [ce₁, ce₂]; unfold pairCount; ring, by rw [hadef]; ring, pd, plim⟩,
    ⟨?_, ?_, by rw [hL₁, hL₂]; ring, by rw [hL₁, hL₂]; ring, ?_⟩,
    ⟨N1, N2, N3, N4, N5, P1, P2, P3⟩⟩
  · rw [ce₁, ce₂, hl₁, hl₂, hadef]
    field_simp
    ring
  · rw [hl₁, hl₂, hadef]
    field_simp
  · intro h₁ h₂
    rw [hL₁, hL₂]
    exact published_sum_cannot_give_both l₁ l₂ d hd h₁ h₂

/-! ## Axioms -/

#print axioms count_derivs
#print axioms chain_from_count
#print axioms one_minus_t_vs_sqrt
#print axioms chain_readings_vs_near
#print axioms sqrt_third_order
#print axioms pair_near_remainder
#print axioms pair_minus_near_readings
#print axioms published_sum_near_far
#print axioms published_sum_cannot_give_both
#print axioms near_bounds
#print axioms near_far_numbers
#print axioms far_place_numbers
#print axioms two_body_count_headline

end Proofs.FieldEquations
