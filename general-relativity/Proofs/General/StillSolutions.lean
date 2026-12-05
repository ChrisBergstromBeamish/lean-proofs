import Mathlib
import Proofs.General.FieldEquations

/-!
# General/StillSolutions: what the totals of a still solution give every observer on a platform

Module `Proofs.General.StillSolutions` (Document 3, result 3.5 (iv); 4 December 2026). Imports
Mathlib and `Proofs.General.FieldEquations` (the class `StillArrangement`, `readingField`,
`boxReadings`, `amountReadBox`, `box_readings_eq`, `readingField_contDiffOn`,
`laplacian_divergence_form`). No existing file is changed.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

## The claim

* **`still_solution_amount_over_clock`** (derivation: `GR-Dec 3\doc3\derive\CE_I.md`, section 3.6,
  the bullet "What the totals can and cannot test in a still solution"). For every still
  arrangement whose time–time Ricci component vanishes at every place outside a set `K` of places
  (the source), at one moment: (i) the sum of the converted readings over the faces of a box is the
  same for every box that holds `K` inside it; (ii) with the law of gravity at infinite distance
  along a sequence of boxes that holds every place from some step on, every observer on a platform,
  with clock rate `f_p`, reads inside every such box the amount `𝓜/f_p`, so `f_p·m_V(p) = 𝓜`.

Every other theorem of the module is a step inside it (a lemma that serves a proof is a step
inside it).

## Which of Einstein's objects it tests

Object (3), a solution of his equations, and only its totals inside closed surfaces. His equation
for empty space outside the source, and the reading of his time–time component as `−C²f²` (the
metric `−C²f²dT² + h` of `arrangementMetric`), are IMPORTS on the comparison side; both are
hypotheses of the statement and nothing else. The statement is not a result for or against his
equations: it says that the totals of a still solution, read with its own clock, give each observer
on a platform `𝓜/f_p`, the amount every observer's law holds under A3.3, and not the one fixed
number `𝓜` for every observer. So the totals over the boxes around the whole source cannot separate
a still solution from the conservation laws; with the derivation's Q5, first bullet (regions that
cut the source), and its bullet on the cycles, neither of them in this module, a solution of his
equations can be tested against them only where something moves or changes in time, or for
observers in motion in it (CE_I 3.6).

## The class

`StillArrangement C f h U` (`C ≠ 0`; `U` open; `f > 0` and `h` symmetric positive definite, with
three continuous derivatives on `U`) with `U` holding every place outside `K`. `K` is any set of
places: inside `K` the clock rate and the rulers need not be of the class, or defined. Every box of
labels that holds `K` inside its interior, every moment, every `G`, every `𝓜`, every observer on a
platform with clock rate `f_p > 0`. One time coordinate and three distance coordinates: the
specific case the author allows. No body, centre, number of bodies, chosen clock, power or special
place is in a hypothesis. The `4π` is produced by the mathematics of the reading
(`amountReadBox`).

## What this module does not show

* Every closed surface around the source: the derivation states the result for every closed
  surface; the Lean carries boxes of labels, for the surfaces around the source and for the
  sequence at infinite distance (the class that `conserved_iff_clock_curvature_totals` carries).
  The Lean statement is narrower than its derivation in this one respect.
* Regions that cut the source, arrangements that change in time, observers in motion, metrics with
  a term joining the time and a place: outside this statement.
-/

open Filter Topology Real MeasureTheory

namespace Proofs.General.StillSolutions

open Proofs.KnownFalse
open Proofs.BianchiGeneral
open Proofs.General.DoesNotImply
open Proofs.FieldEquations
open Proofs.General.Curvature
open Proofs.General.FieldEquations

/-! ## 1. The sum over the faces of a box, for every vector of functions -/

/-- **The sum over the faces of the box `Icc a b`, outward on each face, of a vector `F` of functions
on the places.** For `F = readingField C f h` it is `boxReadings C f h a b` (`boxReadings_eq_faceSum`).
A definition (mathematics). -/
noncomputable def faceSum (F : Fin 3 → E3 → ℝ) (a b : E3) : ℝ :=
  ∑ i : Fin 3, ((∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      F i (Fin.insertNth i (b i) y)) -
    ∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      F i (Fin.insertNth i (a i) y))

/-- A step: `boxReadings` is the face sum of the readings vector. -/
theorem boxReadings_eq_faceSum (C : ℝ) (f : E3 → ℝ) (h : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (a b : E3) : boxReadings C f h a b = faceSum (readingField C f h) a b := rfl

/-- A step (mathematics): the integral over a box of labels of a face splits at every cut `c` of
the label `j` into the integrals over the two boxes on either side (they meet on a set of zero
area). -/
theorem setIntegral_Icc_split {g : (Fin 2 → ℝ) → ℝ} {lo hi : Fin 2 → ℝ} (j : Fin 2) {c : ℝ}
    (hg : IntegrableOn g (Set.Icc lo hi)) (hlo : lo j ≤ c) (hhi : c ≤ hi j) :
    ∫ y in Set.Icc lo hi, g y =
      (∫ y in Set.Icc lo (Function.update hi j c), g y) +
        ∫ y in Set.Icc (Function.update lo j c) hi, g y := by
  have hU : Set.Icc lo hi =
      Set.Icc lo (Function.update hi j c) ∪ Set.Icc (Function.update lo j c) hi := by
    ext y
    simp only [Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : y j ≤ c
      · left
        refine ⟨h1, fun k => ?_⟩
        by_cases hk : k = j
        · subst hk; simpa using hy
        · simpa [Function.update_of_ne hk] using h2 k
      · right
        refine ⟨fun k => ?_, h2⟩
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self]; linarith
        · simpa [Function.update_of_ne hk] using h1 k
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨h1, fun k => ?_⟩
        have := h2 k
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self] at this; linarith
        · simpa [Function.update_of_ne hk] using this
      · refine ⟨fun k => ?_, h2⟩
        have := h1 k
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self] at this; linarith
        · simpa [Function.update_of_ne hk] using this
  have hnull : AEDisjoint volume (Set.Icc lo (Function.update hi j c))
      (Set.Icc (Function.update lo j c) hi) := by
    refine measure_mono_null (t := {y : Fin 2 → ℝ | y j = c}) ?_ ?_
    · rintro y ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
      have a1 := h2 j
      have a2 := h3 j
      simp only [Function.update_self] at a1 a2
      exact le_antisymm a1 a2
    · rw [MeasureTheory.volume_pi]
      exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) j c
  have h1 : IntegrableOn g (Set.Icc lo (Function.update hi j c)) :=
    hg.mono_set (hU ▸ Set.subset_union_left)
  have h2 : IntegrableOn g (Set.Icc (Function.update lo j c) hi) :=
    hg.mono_set (hU ▸ Set.subset_union_right)
  conv_lhs => rw [hU]
  exact setIntegral_union₀ hnull measurableSet_Icc.nullMeasurableSet h1 h2

/-- A step (mathematics): a vector continuous on a set of places is integrable on every compact
face that lies in that set. -/
theorem face_integrable {F : Fin 3 → E3 → ℝ} {W : Set E3} (hW : ∀ i, ContinuousOn (F i) W)
    (i : Fin 3) (v : ℝ) {S : Set (Fin 2 → ℝ)} (hS : IsCompact S)
    (hin : ∀ y ∈ S, Fin.insertNth i v y ∈ W) :
    IntegrableOn (fun y => F i (Fin.insertNth i v y)) S :=
  ContinuousOn.integrableOn_compact hS
    ((hW i).comp (Continuous.finInsertNth (X := Fin 2 → ℝ) (A := fun _ => ℝ) i
      continuous_const continuous_id).continuousOn hin)

/-- A step (mathematics): cutting a box across the label `k` at `c`, the face sum of the box is the
sum of the face sums of the two pieces (the cut face enters once outward from each piece, and the
two entries cancel). -/
theorem faceSum_split (F : Fin 3 → E3 → ℝ) {W : Set E3} (hW : ∀ i, ContinuousOn (F i) W)
    {a b : E3} (k : Fin 3) {c : ℝ} (hac : a k ≤ c) (hcb : c ≤ b k)
    (hface : ∀ i, i ≠ k → ∀ y ∈ Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      Fin.insertNth i (a i) y ∈ W ∧ Fin.insertNth i (b i) y ∈ W) :
    faceSum F a b = faceSum F a (Function.update b k c) + faceSum F (Function.update a k c) b := by
  unfold faceSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i = k
  · subst hik
    have e1 : Function.update b i c ∘ Fin.succAbove i = b ∘ Fin.succAbove i :=
      Function.update_comp_eq_of_forall_ne _ _ (Fin.succAbove_ne i)
    have e2 : Function.update a i c ∘ Fin.succAbove i = a ∘ Fin.succAbove i :=
      Function.update_comp_eq_of_forall_ne _ _ (Fin.succAbove_ne i)
    rw [e1, e2, Function.update_self, Function.update_self]
    ring
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
    have e1 : Function.update b k c ∘ Fin.succAbove i =
        Function.update (b ∘ Fin.succAbove i) j c := by
      rw [← hj]; exact Function.update_comp_eq_of_injective _ (Fin.succAbove_right_injective) _ _
    have e2 : Function.update a k c ∘ Fin.succAbove i =
        Function.update (a ∘ Fin.succAbove i) j c := by
      rw [← hj]; exact Function.update_comp_eq_of_injective _ (Fin.succAbove_right_injective) _ _
    have hb : Function.update b k c i = b i := Function.update_of_ne hik _ _
    have ha : Function.update a k c i = a i := Function.update_of_ne hik _ _
    rw [e1, e2, hb, ha]
    have hl : (a ∘ Fin.succAbove i) j ≤ c := by simp only [Function.comp, hj]; exact hac
    have hh : c ≤ (b ∘ Fin.succAbove i) j := by simp only [Function.comp, hj]; exact hcb
    have hI1 := face_integrable hW i (b i) isCompact_Icc fun y hy => (hface i hik y hy).2
    have hI2 := face_integrable hW i (a i) isCompact_Icc fun y hy => (hface i hik y hy).1
    rw [setIntegral_Icc_split j hI1 hl hh, setIntegral_Icc_split j hI2 hl hh]
    ring

/-- A step (mathematics): for a box `lo ≤ a ≤ b ≤ hi`, if every box that does not meet the open box
`(a, b)` has face sum zero, the face sum of `(lo, hi)` is that of the box cut down to `[a k, b k]`
across the label `k`. -/
theorem faceSum_peel (F : Fin 3 → E3 → ℝ) {a b : E3} (hab : a ≤ b)
    (hW : ∀ i, ContinuousOn (F i) {x : E3 | ∃ i, x i ≤ a i ∨ b i ≤ x i})
    (hzero : ∀ lo hi : E3, lo ≤ hi →
      (∀ x ∈ Set.Icc lo hi, ∃ i, x i ≤ a i ∨ b i ≤ x i) → faceSum F lo hi = 0)
    {lo hi : E3} (hla : lo ≤ a) (hbh : b ≤ hi) (k : Fin 3) :
    faceSum F lo hi = faceSum F (Function.update lo k (a k)) (Function.update hi k (b k)) := by
  set W : Set E3 := {x : E3 | ∃ i, x i ≤ a i ∨ b i ≤ x i}
  have hfaces : ∀ lo' hi' : E3, lo' ≤ a → b ≤ hi' → ∀ i,
      ∀ y : Fin 2 → ℝ, Fin.insertNth i (lo' i) y ∈ W ∧ Fin.insertNth i (hi' i) y ∈ W := by
    intro lo' hi' h1 h2 i y
    refine ⟨⟨i, Or.inl ?_⟩, ⟨i, Or.inr ?_⟩⟩
    · rw [Fin.insertNth_apply_same]; exact h1 i
    · rw [Fin.insertNth_apply_same]; exact h2 i
  -- first split at a k
  have s1 := faceSum_split F hW k (hla k) ((hab k).trans (hbh k))
    (fun i _ y _ => hfaces lo hi hla hbh i y)
  -- second split at b k
  have hla' : Function.update lo k (a k) ≤ a := by
    intro i; by_cases hi : i = k
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact hla i
  have s2 := faceSum_split F hW (a := Function.update lo k (a k)) (b := hi) k
    (by rw [Function.update_self]; exact hab k) (hbh k)
    (fun i _ y _ => hfaces _ hi hla' hbh i y)
  rw [Function.update_idem] at s2
  have z1 : faceSum F lo (Function.update hi k (a k)) = 0 := by
    refine hzero _ _ ?_ ?_
    · intro i; by_cases hi' : i = k
      · subst hi'; rw [Function.update_self]; exact hla i
      · rw [Function.update_of_ne hi']; exact (hla i).trans ((hab i).trans (hbh i))
    · intro x hx
      refine ⟨k, Or.inl ?_⟩
      have := hx.2 k
      rwa [Function.update_self] at this
  have z2 : faceSum F (Function.update lo k (b k)) hi = 0 := by
    refine hzero _ _ ?_ ?_
    · intro i; by_cases hi' : i = k
      · subst hi'; rw [Function.update_self]; exact hbh i
      · rw [Function.update_of_ne hi']; exact (hla i).trans ((hab i).trans (hbh i))
    · intro x hx
      refine ⟨k, Or.inr ?_⟩
      have := hx.1 k
      rwa [Function.update_self] at this
  rw [s1, s2, z1, z2]
  ring

/-- A step (mathematics): if every box that does not meet the open box `(a, b)` has face sum zero,
every box that holds `(a, b)` has the face sum of `(a, b)` (the part between the two boxes is cut
into six boxes, each outside the open box). -/
theorem faceSum_annulus (F : Fin 3 → E3 → ℝ) {a b : E3} (hab : a ≤ b)
    (hW : ∀ i, ContinuousOn (F i) {x : E3 | ∃ i, x i ≤ a i ∨ b i ≤ x i})
    (hzero : ∀ lo hi : E3, lo ≤ hi →
      (∀ x ∈ Set.Icc lo hi, ∃ i, x i ≤ a i ∨ b i ≤ x i) → faceSum F lo hi = 0)
    {A B : E3} (hAa : A ≤ a) (hbB : b ≤ B) :
    faceSum F A B = faceSum F a b := by
  have step : ∀ lo hi : E3, lo ≤ a → b ≤ hi → ∀ k : Fin 3,
      faceSum F lo hi = faceSum F (Function.update lo k (a k)) (Function.update hi k (b k)) ∧
      Function.update lo k (a k) ≤ a ∧ b ≤ Function.update hi k (b k) := by
    intro lo hi h1 h2 k
    refine ⟨faceSum_peel F hab hW hzero h1 h2 k, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i = k
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact h1 i
    · by_cases hi : i = k
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact h2 i
  obtain ⟨e0, l0, h0⟩ := step A B hAa hbB 0
  obtain ⟨e1, l1, h1⟩ := step _ _ l0 h0 1
  obtain ⟨e2, -, -⟩ := step _ _ l1 h1 2
  rw [e0, e1, e2]
  congr 1
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp

/-! ## 2. The readings around the source, and the headline -/

/-- A step: where the time–time Ricci component of `−C²f²dT² + h` vanishes outside `K`, every box
that holds the box `(a, b)`, with `K` inside the open box `(a, b)`, has the readings of `(a, b)` on
its faces. By `laplacian_divergence_form` (`R₀₀ = C²f·h^{ab}∇_a∇_b f`, so the Laplacian on the
rulers vanishes outside `K`) and the divergence theorem on each box outside `K`
(`box_readings_eq`). -/
theorem readings_same_around_source {C : ℝ} {f : E3 → ℝ} {h : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {U : Set E3} (D : StillArrangement C f h U) {K : Set E3} (hKU : ∀ x, x ∉ K → x ∈ U)
    {t₀ : ℝ} (hE : ∀ x, x ∉ K → ricci (arrangementMetric C f h) (Matrix.vecCons t₀ x) 0 0 = 0)
    {a b : E3} (hab : a ≤ b) (hK : ∀ x ∈ K, ∀ i, a i < x i ∧ x i < b i)
    {A B : E3} (hAa : A ≤ a) (hbB : b ≤ B) :
    boxReadings C f h A B = boxReadings C f h a b := by
  set W : Set E3 := {x : E3 | ∃ i, x i ≤ a i ∨ b i ≤ x i}
  have hWK : ∀ x ∈ W, x ∉ K := by
    rintro x ⟨i, hi⟩ hx
    have := hK x hx i
    rcases hi with hi | hi <;> linarith [this.1, this.2]
  have hWU : W ⊆ U := fun x hx => hKU x (hWK x hx)
  have hlap : ∀ x, x ∉ K → lapRulers h f x = 0 := by
    intro x hx
    have e := (laplacian_divergence_form D (hKU x hx) t₀).2.2.2
    rw [hE x hx] at e
    have hC := D.hC
    have hf := D.f_ne (hKU x hx)
    have : C ^ 2 * f x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hC) hf
    exact (mul_eq_zero.1 e.symm).resolve_left this
  have hW : ∀ i, ContinuousOn (readingField C f h i) W := fun i =>
    ((readingField_contDiffOn D i).continuousOn).mono hWU
  have hzero : ∀ lo hi : E3, lo ≤ hi →
      (∀ x ∈ Set.Icc lo hi, ∃ i, x i ≤ a i ∨ b i ≤ x i) →
        faceSum (readingField C f h) lo hi = 0 := by
    intro lo hi hlh hsub
    rw [← boxReadings_eq_faceSum, box_readings_eq D hlh fun x hx => hWU (hsub x hx)]
    rw [MeasureTheory.setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc
      fun x hx => by simp only; rw [hlap x (hWK x (hsub x hx)), mul_zero, mul_zero]]
    simp
  rw [boxReadings_eq_faceSum, boxReadings_eq_faceSum]
  exact faceSum_annulus _ hab hW hzero hAa hbB

/-- **A still solution of Einstein's equation for empty space gives every observer on a platform the
amount `𝓜/f_p` around the whole source: for every clock rate and every rulers of the class, every
source, every box around it and every observer.**

For every `C ≠ 0`, every set `K` of places (the source), every arrangement of the class
`StillArrangement C f h U` whose open set `U` holds every place outside `K` (inside `K` the clock
rate and the rulers need not be of the class), every moment `t₀`, every `G` and `𝓜`, and every
sequence of boxes `Icc (A n) (B n)` that holds every place from some step on, with the hypotheses

* (E) `R₀₀ = 0` at the moment `t₀` at every place outside `K`, with `R₀₀` the time–time component of
  `ricci` of `−C²f²dT² + h`: his equation for empty space outside the source, with his time–time
  component read as `−C²f²` (both IMPORT, comparison side). Only the time–time component of his
  equation is used, so every metric of the class whose `R₀₀` vanishes outside the source is
  covered, every still solution of his equation among them;
* (N) `boxReadings/(4πG) → 𝓜` along the boxes: the total `(C²/4πG)∮⟨∇_h f, ν⟩_h dA_h` of the
  converted readings over the faces tends to `𝓜`, the law of gravity at infinite distance
  (OBSERVED) in the form of totals over boxes. The derivation's premise is that law at each place,
  `r²g → G𝓜` with `g = C²∇f` and the rulers tending to flat as `f → 1` (CE_I 3.6, P23); it gives (N)
  through the divergence theorem between a large sphere and a large box around it, a closed surface
  that is not a box, which is outside this statement. (N) asks only the totals: neither the law at
  each place nor flat rulers at infinite distance. With (i), (N) is the same as `boxReadings/(4πG) =
  𝓜` for one box around `K`;

then

* (i) the sum of the converted readings over the faces (`boxReadings`) is the same for every box
  that holds `K` inside its interior (its proof uses (E) and not (N); with (E) alone it is the step
  `readings_same_around_source`);
* (ii) with (N): for every box `V` that holds `K` inside its interior and every observer `p` on a
  platform with clock rate `f_p > 0`, `f_p·m_V(p) = 𝓜` and `m_V(p) = 𝓜/f_p`, with `m_V(p)` the
  amount `p` reads inside `V` in its own units (`amountReadBox`).

Proof: `R₀₀ = C²f·h^{ab}∇_a∇_b f` (`laplacian_divergence_form`), so the Laplacian of the clock rate
on the rulers vanishes outside `K`; the part between two boxes around `K` is cut into boxes outside
`K`, on each of which the divergence theorem gives a face sum of zero (`box_readings_eq`); the
sequence of boxes then has the readings of `V` from some step on, and (N) gives `𝓜`.

Hypotheses, with their labels: `D` and `hKU` (the class: mathematics); `hE` (his equation for empty
space and the reading of his time–time component as `−C²f²`: IMPORT, comparison side); `hexh`
(mathematics: the boxes reach infinite distance); `hN` (the law of gravity at infinite distance, OBSERVED, in the form of totals over
boxes: see (N)); `amountReadBox` (DEFINITION, A3.2; its reading as the amount inside is law (T) on the
boundary, `law_from_point_amount`, HINT through H-P), as in `conserved_iff_clock_curvature_totals`.

Class (G3): every clock rate and every rulers of the class outside the source, every set of places
as the source, every box of labels around it, every moment, every `G`, every `𝓜`, every observer on
a platform; no body, centre, number of bodies, chosen clock, power or special place; one time
coordinate and three distance coordinates, the specific case the author allows. GENERAL. Narrower
than the derivation in one respect, said here in so many words: the derivation states the result
for every closed surface around the source; this statement carries boxes of labels.

Which of Einstein's objects it tests: object (3), a solution of his equations, and only its totals
inside closed surfaces. The premise of general relativity it bears on: one fixed number `𝓜` for
every observer. The totals of a still solution, read with its own clock, give each observer on a
platform `𝓜/f_p`, the amount A3.3 puts in each observer's law, and not one number for every
observer. So the totals over the boxes around the whole source cannot separate a still solution
from the conservation laws; with the derivation's Q5, first bullet (regions that cut the source),
and its bullet on the cycles, neither of them in this statement, a solution can be tested against
them only where something moves or changes in time, or for observers in motion in it (CE_I 3.6).
This is not a result for or against his equations.

Gate: G1 Document 3, 3.5 (iv) (its row of "Proves here"); G2 no theorem of the library gives it
(`conserved_iff_clock_curvature_totals` needs the whole box inside the class and gives no limit at
infinite distance; the library has no statement with `R₀₀ = 0`); G3 GENERAL; G4 pass (`K` is any set
of places, no place is singled out); G5 pass (it answers no objection of its own; it says which
object of Einstein's a still arrangement tests); G6 it weakens nothing on file; G7 needed: without it
3.5 (iv) of Document 3 has no Lean statement and the textbook case of Schwarzschild's solution has no
general theorem to be an instance of; G8 N (one new general proof); G9 its physics proof is the
derivation's section 3.6, written for this result. -/
theorem still_solution_amount_over_clock {C : ℝ} {f : E3 → ℝ}
    {h : E3 → Matrix (Fin 3) (Fin 3) ℝ} {U : Set E3} (D : StillArrangement C f h U)
    {K : Set E3} (hKU : ∀ x, x ∉ K → x ∈ U) (t₀ : ℝ)
    (hE : ∀ x, x ∉ K → ricci (arrangementMetric C f h) (Matrix.vecCons t₀ x) 0 0 = 0)
    (G M : ℝ) (A B : ℕ → E3) (hexh : ∀ x : E3, ∀ᶠ n in atTop, x ∈ Set.Icc (A n) (B n))
    (hN : Tendsto (fun n => boxReadings C f h (A n) (B n) / (4 * π * G)) atTop (𝓝 M)) :
    (∀ a b a' b' : E3, a ≤ b → (∀ x ∈ K, ∀ i, a i < x i ∧ x i < b i) →
      a' ≤ b' → (∀ x ∈ K, ∀ i, a' i < x i ∧ x i < b' i) →
        boxReadings C f h a b = boxReadings C f h a' b') ∧
    ∀ a b : E3, a ≤ b → (∀ x ∈ K, ∀ i, a i < x i ∧ x i < b i) →
      ∀ fp : ℝ, 0 < fp →
        fp * amountReadBox C f h G a b fp = M ∧ amountReadBox C f h G a b fp = M / fp := by
  refine ⟨fun a b a' b' hab hK hab' hK' => ?_, fun a b hab hK fp hfp => ?_⟩
  · have e1 := readings_same_around_source D hKU hE hab hK (A := a ⊓ a') (B := b ⊔ b')
      inf_le_left le_sup_left
    have e2 := readings_same_around_source D hKU hE hab' hK' (A := a ⊓ a') (B := b ⊔ b')
      inf_le_right le_sup_right
    rw [← e1, e2]
  · have hev : ∀ᶠ n in atTop, boxReadings C f h (A n) (B n) / (4 * π * G) =
        boxReadings C f h a b / (4 * π * G) := by
      filter_upwards [hexh a, hexh b] with n hna hnb
      rw [readings_same_around_source D hKU hE hab hK hna.1 hnb.2]
    have hlim : Tendsto (fun n => boxReadings C f h (A n) (B n) / (4 * π * G)) atTop
        (𝓝 (boxReadings C f h a b / (4 * π * G))) :=
      tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    have hM : M = boxReadings C f h a b / (4 * π * G) := tendsto_nhds_unique hN hlim
    have e : fp * amountReadBox C f h G a b fp = M := by
      unfold amountReadBox
      rw [hM]
      field_simp
    refine ⟨e, ?_⟩
    rw [← e]
    field_simp

end Proofs.General.StillSolutions

/-! ## 3. The axioms of every theorem -/

#print axioms Proofs.General.StillSolutions.boxReadings_eq_faceSum
#print axioms Proofs.General.StillSolutions.setIntegral_Icc_split
#print axioms Proofs.General.StillSolutions.face_integrable
#print axioms Proofs.General.StillSolutions.faceSum_split
#print axioms Proofs.General.StillSolutions.faceSum_peel
#print axioms Proofs.General.StillSolutions.faceSum_annulus
#print axioms Proofs.General.StillSolutions.readings_same_around_source
#print axioms Proofs.General.StillSolutions.still_solution_amount_over_clock
