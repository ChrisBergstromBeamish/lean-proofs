import Mathlib
import Proofs.General.CircumstancesCounterexamples
import Proofs.General.AtOnceCycles

/-!
# Instances/Machine: the author's machine, as an instance of the general results

Module `Proofs.Instances.Machine` (Document 5, "Conservation Requires That Changes Are
Instantaneous", folder `doc5`, section 3.7, the worked examples; 4 December 2026). An INSTANCE file:
it imports only Mathlib and general files, and every theorem in it applies a general theorem to the
case's data and discharges its hypotheses. No physical step is proved here.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

**The general results it is an instance of.** The general Lean: `constant_runs_a_machine_that_creates_energy`,
its conjunct (iv) (the box cycle held on platforms), with `boxCycle` and the holders' leg
`cycle_legs_along_path` (`Proofs/General/CircumstancesCounterexamples.lean`). The general derivation:
`doc3\derive\CE_I.md`, M4 and section 4.4 (Document 3, 3.6, and its 7.1); the worked example as an
instance of it: `doc5\derive\ATONCE_SUPPLEMENT.md`, section 4, step 4, as corrected by its
independent check `reviews\CHECK-ATONCE2.md` (C-8, C-9, C-24, C-25).

**The case's data (the author's steps (a) to (d) of 23 November 2026, the still half of his
machine).** A path `x` at one moment of a still arrangement, from the upper place `x a` (where the
contents of the box start moving: his (c)) to the lower place `x b` (where they stop and are put
together again: his (d)); the walls' and the contents' rest amounts `μ_w`, `μ_c`; the contents'
velocity `u` relative to the holder, below `C`, with `K = (γ(u) − 1) μ_c C²`. Two readings of where
the energy `K` comes from (CHECK-ATONCE2, C-8): a store at each end of the path, outside the box
(the reading of conjunct (iv)); or his own store, the pair's potential energy, carried up in his (b)
and held with the box at `K/C²` (A3.1 with P14), in which the store's own lift is a second
application of the holders' leg (`ownStoreCycle`).

**The first worked example of 3.7, `two_surfaces_cycle` (IL-2), written by LEAN-W5 (4 December
2026).** LEAN-W3 left it unwritten because its general statement, `causal_response_cycle` (GL-5,
Theorem M3 of the supplement), was not written; LEAN-W5 wrote that statement
(`Proofs/General/AtOnceCycles.lean`) and then this instance of it and of
`cycle_amount_eq_mismatch_work` (`instant_self_response_machine` is applied inside the general
statement, its conjunct (iv)). The case's data: the author's two closed surfaces `S_k` and `S_l`,
their contents the parts `a` with `inK a` and the others; the pure placement law's kernels
`k_ab = −H_ab δ(σ − τ_ab)`, `k_aa = −H_aa δ` (`placementMeasure`, `placementDensity`); the cycle of
the two surfaces (`twoSurfaceAmplitude`). Its general derivation: `doc5\derive\ATONCE_SUPPLEMENT.md`,
3.2 (M1 to M4) and section 4, step 3, as corrected by `reviews\CHECK-ATONCE2.md` (C-4, C-7, C-24).
This file imports, since LEAN-W5, the general file `Proofs.General.AtOnceCycles` as well.

Which of Einstein's objects it tests: his one fixed number, held as the amount (reading P20, the
object tested, comparison side); with the amount held as `𝓜/f` (P14), the cycle returns nothing.
`two_surfaces_cycle` tests none of his three objects: it tests the premise that a change acts on the
other bodies only after the light-time (𝔇), with H1 for its reading.
No place and no region is singled out.
-/

open Filter Topology

namespace Proofs.Instances.Machine

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.Motion
open Proofs.General.CircumstancesCounterexamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The author's own-store reading of his steps (a) to (d), in A's units** (CHECK-ATONCE2, C-8,
script c3 (4c)): every reading converted by the clock rate at its place (A3.2). Along the path from
`a` (the upper place) to `b` (the lower place): the holders' leg with the moving contents held at
`mUp` (his (d)), the holders' leg with the contents at rest held at `mDown` (his (b), the same path
run the other way), and the store's own lift: the pair's potential energy `K`, carried with the box
and held at `K/C²` (A3.1: every potential energy added in once; P14: the holder holds the box's
complete own amount). No store stands outside the box. A definition (the case's account of his
cycle). -/
noncomputable def ownStoreCycle (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (a b K mUp mDown : ℝ) : ℝ :=
  -(∫ s in a..b, f (x s) * (mUp * C ^ 2 * (g (x s) (x' s) / (C ^ 2 * f (x s))))) +
    (∫ s in a..b, f (x s) * (mDown * C ^ 2 * (g (x s) (x' s) / (C ^ 2 * f (x s))))) +
    (∫ s in a..b, f (x s) * (K * (g (x s) (x' s) / (C ^ 2 * f (x s)))))

/-- Instance of `constant_runs_a_machine_that_creates_energy` and `cycle_legs_along_path` (`Proofs/General/CircumstancesCounterexamples.lean`).
**IL-1: the author's lift, expansion and fall (his steps (a) to (d), the still half of his
machine) is conjunct (iv) of the general box cycle, with the store's own lift as a second
application of the holders' leg.**

The case: a path `x` at one moment from the upper place `x a` (his (c): the contents start moving)
to the lower place `x b` (his (d): they stop and are put together again), the walls' and contents'
rest amounts `μ_w`, `μ_c`, the contents' velocity `u`, `K = (γ(u) − 1) μ_c C²`. Conclusions, with
`f_top = f(x a)`, `f_bottom = f(x b)`:

* (i) the stores at the upper and the lower place, outside the box (conjunct (iv)): for all held
  amounts the cycle is `(f_bottom − f_top)(K − (m_up − m_down)C²)`; with P14
  (`m_up = μ_w + γμ_c`, `m_down = μ_w + μ_c`) it is 0; with P20 (`m_up = m_down = μ_w + μ_c`) it is
  `μ_c C²(γ − 1)(f_bottom − f_top)`;
* (ii) the legs (the holders' leg, `cycle_legs_along_path`): his step (d), the moving contents
  lowered holding `μ_w + γμ_c`, delivers more than his step (b), the contents at rest lifted holding
  `μ_w + μ_c`, takes, by exactly `K(f_top − f_bottom)`; the stores' entries `−f_top K + f_bottom K`
  cancel it (that is (i) with P14);
* (iii) his own store (CHECK-ATONCE2, C-8): for all held amounts `ownStoreCycle` equals the box cycle
  of (i), so it is 0 with P14 and `μ_c C²(γ − 1)(f_bottom − f_top)` with P20; and with his own store
  held at `K/C²` on the lift, his step (d) delivers exactly what his step (b) takes;
* (iv) where the contents move (`μ_c > 0`, `u ≠ 0`) and the lower place has the smaller clock rate,
  with P20 the stores lose in his order of steps (the cycle is negative) and gain in the reverse
  order (the same path run from `x b` to `x a`: the cycle is positive). The sign uses
  `energyFactor_facts` (`Proofs/General/Motion.lean`: `γ ≥ 1`) on the values of conjunct (iv).

Hypotheses discharged, with their labels: the path's derivative (`hx`), the positive clock rate
along it (`hpos`) and the continuity of the integrand (`hk`): mathematics, the case's path; the
clock step along it (`hstep`): DERIVED (`clockStep_from_conservation`); the speed below `C` (`hu`)
and `K = (γ − 1)μ_c C²` (`hK`): special relativity at a place (IMPORT CS-P11, reduced); `S`:
DEFINITION; the general theorem's index type: `Unit` (no store index is used by conjunct (iv)).
Held amounts: P14, DERIVED (PATHS_DERIVATION Step 3 (i), on its premise P7, IMPORT reduced); P20, the
one fixed number, the object tested (comparison side). In (iv): `μ_c > 0`, `u ≠ 0` (his (c): the
contents move) and `f_bottom < f_top` (the lower place, near the heavy object, has the smaller clock
rate): the case's data, HYPOTHESES of (iv). The account `ownStoreCycle`: DEFINITION (A3.1, P14).

Which of Einstein's objects it tests: his one fixed number (P20). The premise of general relativity
it touches: one number for the amount of energy, held in every observer's law; with it (P20) the cycle
returns `μ_c C²(γ − 1)(f_bottom − f_top)`, which is not zero exactly where the contents move
(`μ_c ≠ 0`, `u ≠ 0`) between places of different clock rates (conjunct (iv) of the general
theorem); with `𝓜/f` (P14) it returns nothing. WORKED EXAMPLE (the author's, by name):
`ATONCE_SUPPLEMENT.md`, section 4, step 4, with CHECK-ATONCE2, C-8, C-9. -/
theorem lift_expand_fall_cycle (S : Setting) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / S.c ^ 2) • g (x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (x s))
    (hk : ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (x s))) (Set.uIcc a b))
    (μw μc K : ℝ) (u : E) (hu : ‖u‖ ^ 2 < S.c ^ 2)
    (hK : K = (energyFactor S.c u - 1) * μc * S.c ^ 2) :
    -- (i) the stores outside the box: conjunct (iv)
    (∀ mUp mDown : ℝ, boxCycle S.c f g x x' a b K mUp mDown =
      (f (x b) - f (x a)) * (K - (mUp - mDown) * S.c ^ 2)) ∧
    boxCycle S.c f g x x' a b K (μw + energyFactor S.c u * μc) (μw + μc) = 0 ∧
    boxCycle S.c f g x x' a b K (μw + μc) (μw + μc) =
      μc * S.c ^ 2 * (energyFactor S.c u - 1) * (f (x b) - f (x a)) ∧
    -- (ii) the legs: his (d) minus his (b), with P14
    (-(∫ s in a..b, f (x s) * ((μw + energyFactor S.c u * μc) * S.c ^ 2 *
        (g (x s) (x' s) / (S.c ^ 2 * f (x s)))))) -
      (-(∫ s in a..b, f (x s) * ((μw + μc) * S.c ^ 2 *
        (g (x s) (x' s) / (S.c ^ 2 * f (x s)))))) = K * (f (x a) - f (x b)) ∧
    -- (iii) his own store: the same cycle; and (d) delivers what (b) takes
    (∀ mUp mDown : ℝ, ownStoreCycle S.c f g x x' a b K mUp mDown =
      boxCycle S.c f g x x' a b K mUp mDown) ∧
    (-(∫ s in a..b, f (x s) * ((μw + energyFactor S.c u * μc) * S.c ^ 2 *
        (g (x s) (x' s) / (S.c ^ 2 * f (x s)))))) -
      (-(∫ s in a..b, f (x s) * ((μw + μc + K / S.c ^ 2) * S.c ^ 2 *
        (g (x s) (x' s) / (S.c ^ 2 * f (x s)))))) = 0 ∧
    -- (iv) the signs with P20: lost in his order, gained in the reverse order
    (0 < μc → u ≠ 0 → f (x b) < f (x a) →
      boxCycle S.c f g x x' a b K (μw + μc) (μw + μc) < 0 ∧
      0 < boxCycle S.c f g x x' b a K (μw + μc) (μw + μc)) := by
  have hC : S.c ≠ 0 := S.hc.ne'
  -- conjunct (iv) of the general theorem, on the path from `a` to `b`
  have hIV := (constant_runs_a_machine_that_creates_energy (ι := Unit) S f).2.2.2.2.2
  have fwd := fun mUp mDown => hIV g x x' a b hx hstep hpos hk μw μc K mUp mDown u hu hK
  -- the same conjunct on the path run from `b` to `a` (the reverse order of steps)
  have hx' : ∀ s ∈ Set.uIcc b a, HasDerivAt x (x' s) s := by
    rw [Set.uIcc_comm]; exact hx
  have hstep' : ∀ s ∈ Set.uIcc b a, HasFDerivAt f ((1 / S.c ^ 2) • g (x s)) (x s) := by
    rw [Set.uIcc_comm]; exact hstep
  have hpos' : ∀ s ∈ Set.uIcc b a, 0 < f (x s) := by
    rw [Set.uIcc_comm]; exact hpos
  have hk' : ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (x s))) (Set.uIcc b a) := by
    rw [Set.uIcc_comm]; exact hk
  have bwd := fun mUp mDown => hIV g x x' b a hx' hstep' hpos' hk' μw μc K mUp mDown u hu hK
  -- the holders' leg along the path
  obtain ⟨hleg, -, -⟩ := cycle_legs_along_path S.c hC f g x x' a b hx hstep hpos hk
  have hγ := (energyFactor_facts hC u hu).2.2.2
  refine ⟨fun mUp mDown => (fwd mUp mDown).1,
    (fwd (μw + energyFactor S.c u * μc) (μw + μc)).2.1 rfl rfl,
    ((fwd (μw + μc) (μw + μc)).2.2 rfl rfl).1, ?_, fun mUp mDown => ?_, ?_, fun hμc hu0 hlow => ?_⟩
  · -- (ii)
    rw [hleg, hleg, hK]
    ring
  · -- (iii) the store's own lift is the holders' leg with the rest energy `K`
    unfold ownStoreCycle boxCycle
    rw [hleg K]
    ring
  · -- (iii) his (d) and his (b) with his own store
    rw [hleg, hleg, hK]
    field_simp
    ring
  · -- (iv)
    have hval := ((fwd (μw + μc) (μw + μc)).2.2 rfl rfl)
    have hvalb := ((bwd (μw + μc) (μw + μc)).2.2 rfl rfl)
    have hne : boxCycle S.c f g x x' a b K (μw + μc) (μw + μc) ≠ 0 := by
      intro h0
      rcases hval.2.2.1 h0 with h | h | h
      · exact hμc.ne' h
      · exact hu0 h
      · exact hlow.ne' h
    have hneb : boxCycle S.c f g x x' b a K (μw + μc) (μw + μc) ≠ 0 := by
      intro h0
      rcases hvalb.2.2.1 h0 with h | h | h
      · exact hμc.ne' h
      · exact hu0 h
      · exact hlow.ne h
    have hc2 : 0 < S.c ^ 2 := by positivity
    have hle : boxCycle S.c f g x x' a b K (μw + μc) (μw + μc) ≤ 0 := by
      rw [hval.1]
      have h1 : 0 ≤ μc * S.c ^ 2 * (energyFactor S.c u - 1) :=
        mul_nonneg (mul_nonneg hμc.le hc2.le) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
    have hge : 0 ≤ boxCycle S.c f g x x' b a K (μw + μc) (μw + μc) := by
      rw [hvalb.1]
      have h1 : 0 ≤ μc * S.c ^ 2 * (energyFactor S.c u - 1) :=
        mul_nonneg (mul_nonneg hμc.le hc2.le) (by linarith)
      exact mul_nonneg h1 (by linarith)
    exact ⟨lt_of_le_of_ne hle hne, lt_of_le_of_ne hge (Ne.symm hneb)⟩

/-! ## IL-2: the author's two closed surfaces under the pure placement law (LEAN-W5) -/

section TwoSurfaces

open MeasureTheory
open scoped Matrix ComplexConjugate
open MathForCodex1 Proofs.General.AtOnceCycles

variable {ι d : Type*} [Fintype ι] [Fintype d]

/-- **The case's kernels, their measures**: the pure placement law (AG D5, its pure form; CHECK-ATONCE2
C-4) acts on coordinate `α` of part `a` with what coordinate `β` of part `b` did `τ_ab` earlier:
`ρ_αβ = δ(σ − τ_ab)` at every order (only the order `0` is used). Case data (a definition). -/
noncomputable def placementMeasure (τ : ι → ι → ℝ) (α β : ι × d) (_ : ℕ) : Measure ℝ :=
  Measure.dirac (τ α.1 β.1)

/-- **The case's kernels, their densities**: `m_αβ = −H_αβ`, with `H = D²𝒰` at the still
arrangement. Case data (a definition). -/
noncomputable def placementDensity (H : ι × d → ι × d → ℝ) (α β : ι × d) (_ : ℕ) (_ : ℝ) : ℝ :=
  -H α β

/-- **The cycle of the two surfaces** (the supplement's section 4, step 3): the parts inside `S_k`
(`inK a`) move with the amplitudes `X_K`, the parts inside `S_l` with `X_L` and the phase `φ`. Case
data (a definition). -/
noncomputable def twoSurfaceAmplitude (inK : ι → Prop) [DecidablePred inK] (XK XL : ι × d → ℂ)
    (φ : ℝ) (α : ι × d) : ℂ :=
  if inK α.1 then XK α else Complex.exp (Complex.I * φ) * XL α

/-- **A block of the work form**: `Σ_{α ∈ P, β ∈ Q} conj(Y_α) A_αβ Z_β`, for two groups of parts.
A definition (mathematics of the case). -/
noncomputable def blockForm (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (A : Matrix (ι × d) (ι × d) ℂ) (Y Z : ι × d → ℂ) : ℂ :=
  ∑ α, ∑ β, if P α.1 ∧ Q β.1 then conj (Y α) * A α β * Z β else 0

omit [Fintype ι] [Fintype d] in
/-- Calculus of the case's own functions: a kernel `c δ(σ − t)` of order `0` sends `f` to
`c f(T − t)`. -/
lemma kernelResponse_placement (t c : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    kernelResponse (fun _ => Measure.dirac t) (fun _ _ => c) 0 f T = c * f (T - t) := by
  simp [kernelResponse]

omit [Fintype ι] [Fintype d] in
/-- Calculus of the case's own functions: the Fourier transform of `c δ(σ − t)` is `c e^{−iΩt}`. -/
lemma kernelFT_placement (t c Ω : ℝ) :
    kernelFT (fun _ => Measure.dirac t) (fun _ _ => c) 0 Ω =
      (c : ℂ) * Complex.exp (-(Complex.I * Ω * t)) := by
  simp [kernelFT]

omit [Fintype ι] [Fintype d] in
/-- Calculus of the case's own functions: for `H` symmetric and the light-times the same both ways,
the pure placement law's `A(Ω)` is `H_αβ sin(Ωτ_ab)` (the supplement's M4 (b), with C-4). -/
lemma responseMatrix_placement (H : ι × d → ι × d → ℝ) (hHsymm : ∀ α β, H α β = H β α)
    (τ : ι → ι → ℝ) (hτsymm : ∀ a b, τ a b = τ b a) (Ω : ℝ) (α β : ι × d) :
    responseMatrix (placementMeasure τ) (placementDensity H) 0 Ω α β =
      ((H α β * Real.sin (Ω * τ α.1 β.1) : ℝ) : ℂ) := by
  rw [responseMatrix, hermPart_apply]
  simp only [Matrix.of_apply]
  have h1 := kernelFT_placement (τ α.1 β.1) (-H α β) Ω
  have h2 := kernelFT_placement (τ β.1 α.1) (-H β α) Ω
  unfold placementMeasure placementDensity
  rw [h1, h2, hHsymm β α, hτsymm β.1 α.1]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  rw [Complex.sin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring_nf

/-- Mathematics of the case: for a Hermitian `A`, the work form of the cycle of the two surfaces is
the form inside `S_k`, plus the form inside `S_l`, plus twice the real part of `e^{iφ}` times the
block that joins them (the supplement's section 4, step 3; CHECK-ATONCE2, c2 (6a)). -/
lemma two_surface_form (inK : ι → Prop) [DecidablePred inK] (A : Matrix (ι × d) (ι × d) ℂ)
    (hA : ∀ α β, conj (A α β) = A β α) (XK XL : ι × d → ℂ) (φ : ℝ) :
    (star (twoSurfaceAmplitude inK XK XL φ) ⬝ᵥ (A *ᵥ twoSurfaceAmplitude inK XK XL φ)).re =
      (blockForm inK inK A XK XK).re +
        (blockForm (fun a => ¬ inK a) (fun a => ¬ inK a) A XL XL).re +
        2 * (Complex.exp (Complex.I * φ) * blockForm inK (fun a => ¬ inK a) A XK XL).re := by
  set e := Complex.exp (Complex.I * φ) with he_def
  have he : conj e * e = 1 := by
    rw [he_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  set SLK : ℂ := ∑ α, ∑ β, if ¬ inK α.1 ∧ inK β.1 then conj (XL α) * A α β * XK β else 0
    with hSLK
  have hpt : ∀ α β, star (twoSurfaceAmplitude inK XK XL φ α) *
      (A α β * twoSurfaceAmplitude inK XK XL φ β) =
      (if inK α.1 ∧ inK β.1 then conj (XK α) * A α β * XK β else 0) +
      (if ¬ inK α.1 ∧ ¬ inK β.1 then conj (XL α) * A α β * XL β else 0) +
      e * (if inK α.1 ∧ ¬ inK β.1 then conj (XK α) * A α β * XL β else 0) +
      conj e * (if ¬ inK α.1 ∧ inK β.1 then conj (XL α) * A α β * XK β else 0) := by
    intro α β
    unfold twoSurfaceAmplitude
    by_cases ha : inK α.1 <;> by_cases hb : inK β.1 <;> simp [ha, hb, ← he_def]
    · ring
    · ring
    · ring
    · linear_combination (conj (XL α) * A α β * XL β) * he
  have htot : star (twoSurfaceAmplitude inK XK XL φ) ⬝ᵥ (A *ᵥ twoSurfaceAmplitude inK XK XL φ) =
      blockForm inK inK A XK XK + blockForm (fun a => ¬ inK a) (fun a => ¬ inK a) A XL XL +
        e * blockForm inK (fun a => ¬ inK a) A XK XL + conj e * SLK := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    simp only [hpt, Finset.sum_add_distrib, blockForm, hSLK, Finset.mul_sum]
  have hconj : conj (e * blockForm inK (fun a => ¬ inK a) A XK XL) = conj e * SLK := by
    rw [map_mul]
    congr 1
    unfold blockForm
    rw [hSLK, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases ha : inK α.1 <;> by_cases hb : inK β.1 <;> simp [ha, hb]
    rw [← hA β α]
    ring
  rw [htot, ← hconj]
  simp only [Complex.add_re, Complex.conj_re]
  ring

/-- Instance of `causal_response_cycle` and `cycle_amount_eq_mismatch_work` (`Proofs/General/AtOnceCycles.lean`).
**IL-2: the author's two closed surfaces and his cycle "bring the Gaussian surfaces together when
the force is strong, and move them away when the force is weak", under the pure placement law and
under the at-once law** (`ATONCE_SUPPLEMENT.md`, section 4, steps 2 and 3, with `CHECK-ATONCE2.md`
C-4, C-7, C-24).

The case: the parts `ι` of the contents of the author's two closed surfaces, those with `inK a`
inside `S_k` and the others inside `S_l`; the coordinates `d` of an orthonormal basis of the places;
a still arrangement with `H = D²𝒰` there, symmetric (`hHsymm`: H2 with two continuous derivatives,
HYPOTHESIS; the symmetry of second derivatives is mathematics); the light-times `τ_ab` between the
parts of the still arrangement, the same both ways (`hτsymm`), zero for a part and itself (`hτself`:
each part's own place at `T`) and positive between two parts (`hτ`: the class 𝔇, the premise under
test, comparison side); a law of what acts whose linear response at the still arrangement is the
pure placement law's (`hlaw`: `F_α = F₀_α − Σ_β H_αβ δx_β(T − τ_ab) + rem`; the case's data, with
LR's remainder `hrem`, `hrem_int`: HYPOTHESIS, UNTRACED). Hypotheses discharged: `hLR` (the pure
placement law's kernels are `ρ = δ(σ − τ_ab)`, `m = −H_αβ`, order `0`: `kernelResponse_placement`);
`hm` (a constant is integrable against a Dirac measure); `hcausal` (`δ(σ − τ_ab)` gives no weight to
the moments before `τ_ab`); `hdiag` of conjunct (iv) (`sin(Ω·0) = 0`: R′ holds); the at-once law's
`hm` of `cycle_amount_eq_mismatch_work` (what acts is `−∇_a𝒰` of the arrangement at the moment).

Conclusions, each an instance:

* (a) `A(Ω)_αβ = H_αβ sin(Ωτ_ab)`, zero on each part's own block (the pure placement law's: C-4;
  for another placement law with a linear response, `−H_ab λ̂_ab` in its place);
* (b) for the cycle of the two surfaces (amplitudes `X_K` inside `S_k`, `X_L` inside `S_l`, phase
  `φ`), `Γ(ε)/ε² → π [X_K^H A_KK X_K + X_L^H A_LL X_L + 2 Re(e^{iφ} X_K^H A_KL X_L)]` (conjunct (i′)
  of `causal_response_cycle`; C-24). Only the last term joins the two surfaces and only it depends
  on `φ`; choosing the phase at which it is largest is the author's "together when the force is
  strong, away when it is weak". Whether that phase makes `Γ > 0` for his chosen amplitudes depends on
  the inside terms, which can outweigh it (C-7);
* (c) at every `Ω > 0` at which some `H_αβ sin(Ωτ_ab)` between two different parts is not zero,
  there is a cycle with `Γ > 0` for every small enough `ε ≠ 0`: the agent gains the same amount every
  period; with H1 (HYPOTHESIS) the total amount grows by `Γ` every period, the author's machine
  (conjunct (iv) of `causal_response_cycle`, which applies `instant_self_response_machine`);
* (d) under the at-once law (what acts on each part is `−∇_a𝒰` of the arrangement at the moment),
  the agent takes up nothing over any cycle, and `Γ = 0` (`cycle_amount_eq_mismatch_work`, its first
  and third conjuncts, with its hypotheses A4, H2, the two returns, passed through).

Which of Einstein's objects it tests: none of the three; it tests 𝔇 (with H1 for the reading).
WORKED EXAMPLE (the author's, by name, msg_1206): `ATONCE_SUPPLEMENT.md`, section 4, steps 2 and 3.
No place and no region is singled out. -/
theorem two_surfaces_cycle (inK : ι → Prop) [DecidablePred inK]
    (H : ι × d → ι × d → ℝ) (hHsymm : ∀ α β, H α β = H β α)
    (τ : ι → ι → ℝ) (hτsymm : ∀ a b, τ a b = τ b a) (hτself : ∀ a, τ a a = 0)
    (hτ : ∀ a b, a ≠ b → 0 < τ a b)
    (F₀ : ι × d → ℝ) (law rem : (ι × d → ℝ → ℝ) → ι × d → ℝ → ℝ)
    (hlaw : ∀ δx α T, law δx α T =
      F₀ α + ∑ β, -H α β * δx β (T - τ α.1 β.1) + rem δx α T)
    (hrem : ∀ (X : ι × d → ℂ) (Ω : ℝ), 0 < Ω → ∃ η : ℝ → ℝ, Tendsto η (𝓝[≠] 0) (𝓝 0) ∧
      ∀ ε, ε ≠ 0 → ∀ α T, |rem (cycleMotion X Ω ε) α T| ≤ |ε| * η ε)
    (hrem_int : ∀ (X : ι × d → ℂ) (Ω ε : ℝ) (α : ι × d) (a b : ℝ),
      IntervalIntegrable (rem (cycleMotion X Ω ε) α) volume a b) :
    -- (a) the pure placement law's `A(Ω)`
    (∀ Ω α β, responseMatrix (placementMeasure τ) (placementDensity H) 0 Ω α β =
      ((H α β * Real.sin (Ω * τ α.1 β.1) : ℝ) : ℂ)) ∧
    -- (b) the cycle of the two surfaces
    (∀ (XK XL : ι × d → ℂ) (φ Ω T₀ : ℝ), 0 < Ω →
      Tendsto (fun ε => cycleWork law (twoSurfaceAmplitude inK XK XL φ) Ω ε T₀ / ε ^ 2)
        (𝓝[≠] 0)
        (𝓝 (Real.pi *
          ((blockForm inK inK (responseMatrix (placementMeasure τ) (placementDensity H) 0 Ω)
              XK XK).re +
            (blockForm (fun a => ¬ inK a) (fun a => ¬ inK a)
              (responseMatrix (placementMeasure τ) (placementDensity H) 0 Ω) XL XL).re +
            2 * (Complex.exp (Complex.I * φ) * blockForm inK (fun a => ¬ inK a)
              (responseMatrix (placementMeasure τ) (placementDensity H) 0 Ω) XK XL).re)))) ∧
    -- (c) a cycle on which the agent gains
    (∀ Ω, 0 < Ω → (∃ α β : ι × d, α.1 ≠ β.1 ∧ H α β * Real.sin (Ω * τ α.1 β.1) ≠ 0) →
      ∃ X : ι × d → ℂ, ∀ T₀, ∀ᶠ ε in 𝓝[≠] 0, 0 < cycleWork law X Ω ε T₀) ∧
    -- (d) under the at-once law: nothing taken up over any cycle
    (∀ {n : ℕ} (x v F G : Fin n → ℝ → E) (ε : Fin n → ℝ → ℝ) (𝒰 : (Fin n → E) → ℝ)
      (𝒰' : ℝ → (Fin n → E) →L[ℝ] ℝ) (a b : ℝ),
      (∀ T ∈ Set.uIcc a b, HasFDerivAt 𝒰 (𝒰' T) (fun i => x i T)) →
      (∀ i, ∀ T ∈ Set.uIcc a b, HasDerivAt (ε i) (inner ℝ (F i T + G i T) (v i T)) T) →
      (∀ i, ∀ T ∈ Set.uIcc a b, HasDerivAt (x i) (v i T) T) →
      (∀ i, x i b = x i a) → (∀ i, ε i b = ε i a) →
      (∀ i, IntervalIntegrable (fun T => inner ℝ (F i T) (v i T)) volume a b) →
      (∀ i, IntervalIntegrable (fun T => inner ℝ (G i T) (v i T)) volume a b) →
      (∀ i, IntervalIntegrable (fun T => 𝒰' T (Pi.single i (v i T))) volume a b) →
      (∀ T ∈ Set.uIcc a b, ∀ i (y : E), inner ℝ (F i T) y = -(𝒰' T (Pi.single i y))) →
      -(∫ T in a..b, ∑ i, inner ℝ (G i T) (v i T)) = 0 ∧
        ∫ T in a..b, ∑ i, inner ℝ (F i T) (v i T) = 0) := by
  haveI : ∀ α β j, IsFiniteMeasure (placementMeasure (d := d) τ α β j) := fun _ _ _ => by
    unfold placementMeasure; infer_instance
  have hm : ∀ α β j, Integrable (placementDensity H α β j) (placementMeasure τ α β j) :=
    fun _ _ _ => integrable_const _
  have hLR : ∀ δx α T, law δx α T = F₀ α +
      ∑ β, kernelResponse (placementMeasure τ α β) (placementDensity H α β) 0 (δx β) T +
        rem δx α T := by
    intro δx α T
    rw [hlaw]
    congr 2
    refine Finset.sum_congr rfl fun β _ => ?_
    exact (kernelResponse_placement (τ α.1 β.1) (-H α β) (δx β) T).symm
  have hcausal : ∀ a b, a ≠ b → ∀ i j k,
      placementMeasure (d := d) τ (a, i) (b, j) k (Set.Iio (τ a b)) = 0 := by
    intro a b _ i j k
    simp [placementMeasure, Measure.dirac_apply' _ measurableSet_Iio]
  obtain ⟨-, -, hlim, -, -, hiv⟩ := causal_response_cycle (placementMeasure τ) (placementDensity H)
    hm 0 F₀ law rem hLR hrem hrem_int τ hτ hcausal
  have hA := responseMatrix_placement H hHsymm τ hτsymm
  refine ⟨hA, fun XK XL φ Ω T₀ hΩ => ?_, fun Ω hΩ ⟨α, β, hab, hne⟩ => ?_, ?_⟩
  · -- (b)
    have h := hlim (twoSurfaceAmplitude inK XK XL φ) Ω T₀ hΩ
    rwa [two_surface_form inK (responseMatrix (placementMeasure τ) (placementDensity H) 0 Ω)
      (fun α β => by rw [responseMatrix]; exact conj_hermPart_apply _ α β) XK XL φ] at h
  · -- (c)
    have hdiag : ∀ a i j,
        responseMatrix (placementMeasure τ) (placementDensity H) 0 Ω (a, i) (a, j) = 0 := by
      intro a i j
      rw [hA]
      simp [hτself]
    have hne' : responseMatrix (placementMeasure τ) (placementDensity H) 0 Ω ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun h0 α) β
      rw [hA, Matrix.zero_apply] at h1
      exact hne (by exact_mod_cast h1)
    obtain ⟨X, -, hX⟩ := hiv Ω hΩ hdiag hne'
    exact ⟨X, hX⟩
  · -- (d)
    intro n x v F G ε 𝒰 𝒰' a b hU hwork hx hxper hεper hFi hGi hUi hF
    have h := cycle_amount_eq_mismatch_work x v F G ε 𝒰 𝒰' a b hU hwork hx hxper hεper hFi hGi
      hUi
    have hm0 : ∀ T ∈ Set.uIcc a b, ∀ i (y : E), inner ℝ (F i T) y + 𝒰' T (Pi.single i y) = 0 :=
      fun T hT i y => by rw [hF T hT i y]; ring
    have h0 := h.2.2 hm0
    exact ⟨by rw [h.1, h.2.1, h0], h0⟩

end TwoSurfaces

end Proofs.Instances.Machine

/-! ## The axioms of every theorem -/

#print axioms Proofs.Instances.Machine.lift_expand_fall_cycle
#print axioms Proofs.Instances.Machine.two_surfaces_cycle
