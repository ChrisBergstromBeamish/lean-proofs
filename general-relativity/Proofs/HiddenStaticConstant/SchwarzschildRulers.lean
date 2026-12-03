import Mathlib
import Proofs.HiddenStaticConstant.Schwarzschild

/-!
# Schwarzschild's form inside `L`: no ruler of any kind keeps the amount of energy

Module `Proofs.HiddenStaticConstant.SchwarzschildRulers` (3 December 2026). Imports Mathlib and
`Proofs.HiddenStaticConstant.Schwarzschild`.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

What is on file (`Schwarzschild.lean`). Read with a ruler of scale `lam` and special relativity at
one place, the continued law of free motion gives a free body of energy `e` the squared amount of
energy `lam ^ 2 * e ^ 2 + (1 + lam ^ 2) * (L / r - 1)` at the distance `r < L` (T4.3,
`continued_law_count`). T4.5 proves that no ruler, even one whose scale changes from place to
place, makes that the same on the whole of `0 < r < L`.

What this module adds. On a part of the inside a ruler of changing scale can keep the amount of
ONE body: `lam r ^ 2 = (C ^ 2 - k ^ 2) / (e ^ 2 + k ^ 2)` with `k ^ 2 = L / r - 1`. That ruler holds
`e`, the energy of the body it measures: it is a different ruler for every body. For TWO bodies
of different energy no ruler of any kind keeps both amounts, between any two different places:

* `continued_no_ruler_two_bodies_two_places`: the algebra;
* `continued_no_ruler_keeps_two_bodies`: the same in readings, from T4.3.

Premises, as in `Schwarzschild.lean`, each a hypothesis: the continued law of free fall
`(dr/dτ)² = c²(e² − 1 + L/r)` (IMPORT, comparison side); special relativity at one place (I1); and
the amount read as `γ √(L/r − 1)`, the clock rate at `r` taken as `√(L/r − 1)` (P7, HINT). Nothing
of general relativity is a premise of a result of ours. The theorems hold for every ruler scale.

What the module does not show: what the clock rates are at places inside the far observer's `L`.
-/

open Real

namespace Proofs.KnownFalse.HiddenStaticConstant

/-- The algebra. `lam r` is the ruler's scale at `r`, any real number at each place. By T4.3 the
squared amount of energy of a free body of energy `e` at `r` is
`lam r ^ 2 * e ^ 2 + (1 + lam r ^ 2) * (L / r - 1)`. If that is the same at two different places
for a body of energy `e₁`, and the same at those two places for a body of energy `e₂`, with
`e₁ ^ 2 ≠ e₂ ^ 2`, there is a contradiction. -/
theorem continued_no_ruler_two_bodies_two_places (S : Setting) (e₁ e₂ : ℝ)
    (he : e₁ ^ 2 ≠ e₂ ^ 2) (lam : ℝ → ℝ) (C₁ C₂ r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hne : r₁ ≠ r₂) :
    ¬ ((lam r₁ ^ 2 * e₁ ^ 2 + (1 + lam r₁ ^ 2) * (S.L / r₁ - 1) = C₁ ∧
        lam r₂ ^ 2 * e₁ ^ 2 + (1 + lam r₂ ^ 2) * (S.L / r₂ - 1) = C₁) ∧
       (lam r₁ ^ 2 * e₂ ^ 2 + (1 + lam r₁ ^ 2) * (S.L / r₁ - 1) = C₂ ∧
        lam r₂ ^ 2 * e₂ ^ 2 + (1 + lam r₂ ^ 2) * (S.L / r₂ - 1) = C₂)) := by
  rintro ⟨⟨a1, a2⟩, b1, b2⟩
  have hL := L_pos S
  have hd : e₁ ^ 2 - e₂ ^ 2 ≠ 0 := sub_ne_zero.mpr he
  have h : (lam r₁ ^ 2 - lam r₂ ^ 2) * (e₁ ^ 2 - e₂ ^ 2) = 0 := by
    linear_combination a1 - b1 - a2 + b2
  have hlam : lam r₁ ^ 2 = lam r₂ ^ 2 := by
    rcases mul_eq_zero.mp h with h' | h'
    · linarith
    · exact absurd h' hd
  have a2' : lam r₁ ^ 2 * e₁ ^ 2 + (1 + lam r₁ ^ 2) * (S.L / r₂ - 1) = C₁ := by
    rw [hlam]; exact a2
  have h3 : (1 + lam r₁ ^ 2) * (S.L / r₁ - S.L / r₂) = 0 := by
    linear_combination a1 - a2'
  have hpos : (1 + lam r₁ ^ 2) ≠ 0 := by positivity
  have h4 : S.L / r₁ = S.L / r₂ := by
    have h5 := (mul_eq_zero.mp h3).resolve_left hpos
    linarith
  rw [div_eq_div_iff h₁.ne' h₂.ne'] at h4
  exact hne (mul_left_cancel₀ hL.ne' h4).symm

/-- The same in readings. Two free bodies of energies `e₁` and `e₂`, `e₁ ^ 2 ≠ e₂ ^ 2`, are read
at two different places `r₁ ≠ r₂` inside `L` with one ruler of any scale `lam r > 0` at each place
and special relativity at one place, along the continued law of free motion. Then the amounts of
energy `γ k`, clock rate `k = √(L/r − 1)`, cannot be the same at the two places for both bodies. -/
theorem continued_no_ruler_keeps_two_bodies (S : Setting) (e₁ e₂ : ℝ) (he : e₁ ^ 2 ≠ e₂ ^ 2)
    (lam : ℝ → ℝ) (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (hL₁ : r₁ < S.L) (h₂ : 0 < r₂) (hL₂ : r₂ < S.L)
    (hne : r₁ ≠ r₂) (hlam₁ : 0 < lam r₁) (hlam₂ : 0 < lam r₂)
    (γa₁ γa₂ γb₁ γb₂ va₁ va₂ vb₁ vb₂ : ℝ)
    (hva₁ : va₁ ^ 2 = S.c ^ 2 * (e₁ ^ 2 - 1 + S.L / r₁))
    (hva₂ : va₂ ^ 2 = S.c ^ 2 * (e₁ ^ 2 - 1 + S.L / r₂))
    (hvb₁ : vb₁ ^ 2 = S.c ^ 2 * (e₂ ^ 2 - 1 + S.L / r₁))
    (hvb₂ : vb₂ ^ 2 = S.c ^ 2 * (e₂ ^ 2 - 1 + S.L / r₂))
    (hγa₁ : γa₁ ^ 2 = 1 + (lam r₁ / Real.sqrt (S.L / r₁ - 1)) ^ 2 * va₁ ^ 2 / S.c ^ 2)
    (hγa₂ : γa₂ ^ 2 = 1 + (lam r₂ / Real.sqrt (S.L / r₂ - 1)) ^ 2 * va₂ ^ 2 / S.c ^ 2)
    (hγb₁ : γb₁ ^ 2 = 1 + (lam r₁ / Real.sqrt (S.L / r₁ - 1)) ^ 2 * vb₁ ^ 2 / S.c ^ 2)
    (hγb₂ : γb₂ ^ 2 = 1 + (lam r₂ / Real.sqrt (S.L / r₂ - 1)) ^ 2 * vb₂ ^ 2 / S.c ^ 2) :
    ¬ (γa₁ * Real.sqrt (S.L / r₁ - 1) = γa₂ * Real.sqrt (S.L / r₂ - 1) ∧
       γb₁ * Real.sqrt (S.L / r₁ - 1) = γb₂ * Real.sqrt (S.L / r₂ - 1)) := by
  rintro ⟨ha, hb⟩
  have qa₁ := continued_law_count S r₁ e₁ (lam r₁) γa₁ va₁ h₁ hL₁ hlam₁ hva₁ hγa₁
  have qa₂ := continued_law_count S r₂ e₁ (lam r₂) γa₂ va₂ h₂ hL₂ hlam₂ hva₂ hγa₂
  have qb₁ := continued_law_count S r₁ e₂ (lam r₁) γb₁ vb₁ h₁ hL₁ hlam₁ hvb₁ hγb₁
  have qb₂ := continued_law_count S r₂ e₂ (lam r₂) γb₂ vb₂ h₂ hL₂ hlam₂ hvb₂ hγb₂
  rw [ha] at qa₁
  rw [hb] at qb₁
  exact continued_no_ruler_two_bodies_two_places S e₁ e₂ he lam
    ((γa₂ * Real.sqrt (S.L / r₂ - 1)) ^ 2) ((γb₂ * Real.sqrt (S.L / r₂ - 1)) ^ 2) r₁ r₂ h₁ h₂ hne
    ⟨⟨qa₁.symm, qa₂.symm⟩, qb₁.symm, qb₂.symm⟩


/-! ## Added after the review REV-6: no clock rate and no ruler, at one place -/

/-- At one place `r` inside `L`, for every clock rate `kap` and every ruler `dℓ = mu dr`: along
the continued law of free fall (IMPORT, comparison side) with special relativity at one place, the
amounts of energy `kap γ` of two free bodies with `e₁² ≠ e₂²` are not both the amounts `e₁`, `e₂`
that the bodies have outside `L`. No clock rate inside `L` is assumed. -/
theorem continued_no_clock_no_ruler (S : Setting) (e₁ e₂ : ℝ) (he : e₁ ^ 2 ≠ e₂ ^ 2) (r : ℝ)
    (h0 : 0 < r) (hL : r < S.L) (kap mu γa γb va vb : ℝ)
    (hva : va ^ 2 = S.c ^ 2 * (e₁ ^ 2 - 1 + S.L / r))
    (hvb : vb ^ 2 = S.c ^ 2 * (e₂ ^ 2 - 1 + S.L / r))
    (hγa : γa ^ 2 = 1 + mu ^ 2 * va ^ 2 / S.c ^ 2)
    (hγb : γb ^ 2 = 1 + mu ^ 2 * vb ^ 2 / S.c ^ 2) :
    ¬ ((kap * γa) ^ 2 = e₁ ^ 2 ∧ (kap * γb) ^ 2 = e₂ ^ 2) := by
  rintro ⟨ha, hb⟩
  have hc := S.hc.ne'
  have hx := inside_pos S r h0 hL
  have ea : (kap * γa) ^ 2 = kap ^ 2 + kap ^ 2 * mu ^ 2 * (e₁ ^ 2 - 1 + S.L / r) := by
    rw [mul_pow, hγa, hva]
    field_simp
  have eb : (kap * γb) ^ 2 = kap ^ 2 + kap ^ 2 * mu ^ 2 * (e₂ ^ 2 - 1 + S.L / r) := by
    rw [mul_pow, hγb, hvb]
    field_simp
  rw [ea] at ha
  rw [eb] at hb
  have h1 : (kap ^ 2 * mu ^ 2 - 1) * (e₁ ^ 2 - e₂ ^ 2) = 0 := by linear_combination ha - hb
  have h2 : kap ^ 2 * mu ^ 2 = 1 := by
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact absurd (sub_eq_zero.mp h) he
  rw [h2] at ha
  nlinarith [sq_nonneg kap]

end Proofs.KnownFalse.HiddenStaticConstant

/-! ## The axioms of every theorem -/

#print axioms Proofs.KnownFalse.HiddenStaticConstant.continued_no_ruler_two_bodies_two_places
#print axioms Proofs.KnownFalse.HiddenStaticConstant.continued_no_ruler_keeps_two_bodies
#print axioms Proofs.KnownFalse.HiddenStaticConstant.continued_no_clock_no_ruler
