import Mathlib

/-!
# The general base: declarations that general files stand on, moved out of files that are not general

Module `Proofs.General.Base` (4 December 2026, LEAN-W3, LO-16 and LO-17 of `reviews\LEAN-OPEN.md`).
Imports Mathlib only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

Each declaration here keeps its full name (its namespace is the one it had), so that no statement
changes; the file it came from imports this one, so every module that saw it still sees it. Moved
only what no page links at its old file (a link carries the file's path; a moved declaration would
leave it pointing at a file that no longer holds it).

* `log_ratio_eq_integral` (OB-2), moved from `Proofs/FieldEquations/OneBody.lean`: with this move
  `Proofs/FieldEquations/SameClock.lean` (and through it `Proofs/AnyClock.lean`) imports no file that
  is not general.
-/

namespace Proofs.FieldEquations

/-- **OB-2: the logarithm of a ratio is the integral of the share gained at each step.** For every
real function `m` with `m > 0` on the interval between `a` and `b` that gains at each step the share
`k` of itself (`dm/ds = m·k`), with `k` continuous there: `ln(m(b)/m(a)) = ∫_a^b k`. Mathematics.

Its readings: with `m` the clock rate `f` and `k = g/(c² f)` it is `clock_ratio_eq_fdr_integral`
(the integral of f · dr along a path, `Proofs/FieldEquations/SameClock.lean`); with `m` an amount of
energy that gains at each step the share `k` of itself (`dm = m·k ds`: work done on the amount as it
is at that moment, `dm = dW/C²`), `ln(m_b/m_a) = ∫_a^b k` (OB-3, `same_work_same_ratio`,
`Proofs/FieldEquations/OneBody.lean`).

Class (G3): every real function with these derivatives, every interval. GENERAL. No body, centre,
number of bodies, chosen clock, power or special place. Which of Einstein's objects it tests: none.
Gate: G1 Document 6, 6.1 (through `clock_ratio_eq_fdr_integral`); G2 it is the step on file (OB-2),
moved here with its name, not a new proof; G3 GENERAL; G4 pass; G5 pass; G6 its statement and proof
are unchanged; G7 needed by `clock_ratio_eq_fdr_integral`; G8 no new proof (moved). -/
theorem log_ratio_eq_integral (m k : ℝ → ℝ) (a b : ℝ)
    (hm : ∀ s ∈ Set.uIcc a b, HasDerivAt m (m s * k s) s)
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < m s) (hk : ContinuousOn k (Set.uIcc a b)) :
    Real.log (m b / m a) = ∫ s in a..b, k s := by
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun s => Real.log (m s)) (k s) s := by
    intro s hs
    have := (hm s hs).log (hpos s hs).ne'
    convert this using 1
    field_simp [(hpos s hs).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hk.intervalIntegrable,
    Real.log_div (hpos b Set.right_mem_uIcc).ne' (hpos a Set.left_mem_uIcc).ne']

end Proofs.FieldEquations

/-! ## The axioms of every theorem -/

#print axioms Proofs.FieldEquations.log_ratio_eq_integral
