import Mathlib
import Proofs.ConservationDoesNotImplyEinstein
import Proofs.HiddenStaticConstant.Basic
import Proofs.HiddenStaticConstant.StaticConstant
import Proofs.HiddenStaticConstant.FunctionPutBack
import Proofs.HiddenStaticConstant.Schwarzschild
import Proofs.HiddenStaticConstant.AgreementIsNotConfirmation
import Proofs.HiddenStaticConstant.CountFromConservation
import Proofs.HiddenStaticConstant.CountPower
import Proofs.HiddenStaticConstant.Damage
import Proofs.FieldEquations.OneBody
import Proofs.FieldEquations.CurvatureForm
import Proofs.EinsteinCorrected
import Proofs.GRConservation

/-!
# SPINE: the eight-step proof of general relativity corrected

Module `Proofs.Spine`. Imports Mathlib, PROOF-1 (`Proofs.ConservationDoesNotImplyEinstein`),
PROOF-2 and PROOF-3 (`Proofs.HiddenStaticConstant.*`), FIELD-1 (`OneBody`, `CurvatureForm`),
`Proofs.EinsteinCorrected` (EC) and `Proofs.GRConservation` (GRC).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. The documents'
conservation is a `def … : Prop` (`ConservationA3`, `MomentumAtAMoment`), used as a hypothesis
or proved to hold; it is never an axiom of Lean. Its last section prints the axioms of every
theorem.

## The author's plan (msg_980, word for word; HINT) and his go (msg_981, "Go with your corrections.")

"1. adopt an AXIOM or premise with the correct conservation laws. 2. Define the conservation laws
GR created. 3. Do the lean proof showing (1) is wrong. 4. Do the lean proof showing that the error
is load bearing in the math 5. Correct the GR show that it agrees with our AXIOM 6. Show the lean
proof that our conservation derivation for GR is correct and agrees with (5) 7. Show the lean proof
that our curvature derivation for GR is correct and agrees with (5) 8. Extend the ideas to the
Schwazchild solution and give a lean proof."

The session's corrections, which he accepted: step 3 means "(2) is wrong", general relativity's
version; step 4's "load bearing" means that each result general relativity reaches that the
conservation laws do not comes from the error, and goes away when the function (the count each
frame reads, `𝓜/f`) replaces the constant.

## The steps, one theorem each

* Step 1 `step1_conservation_A3`: the documents' conservation, `ConservationA3` (the count closes)
  and `MomentumAtAMoment` (the pair forces at one moment add to zero).
* Step 2 `step2_gr_conservation`: general relativity's conservation, GRC's `GRConserves` and
  `grSource`, and the closed-surface test `ClosedSurfaceTest`.
* Step 3 `step3_gr_conservation_wrong`: GRC-3, GRC-2 and GRC-4, with GRC-1 and PROOF-1 inside GRC-3.
* Step 4 `step4_error_load_bearing`: the results general relativity reaches with the constant,
  outside and inside `L`, and what the function gives in their place.
* Step 5 `step5_gr_corrected`: EC-1 (with OB-13) and EC-4.
* Step 6 `step6_conservation_derivation`: OB-6 and OB-11, the same on every exterior `r > r₀ ≥ L`
  with `R_μν = 0` for the derived clock and ruler themselves, and the premises met.
* Step 7 `step7_curvature_derivation`: OB-9, CF-4, CF-5, and CF-1 for the same clock and ruler.
* Step 8 `step8_schwarzschild`: T5.1, T5.2, T5.3, T4.13, the continued form's own vacuum inside
  `L`, and step 4's inside-`L` results.
* Headline `gr_corrected_spine`: the conjunction.

## Step 0. The premises, at their labels

| Premise | Lean name | Label | Steps that use it |
|---|---|---|---|
| The count `𝓜` is the complete count: every energy inside the closed surface, every potential energy included, each once | `Setting.M` (D1) | DEFINITION | all |
| The count's clause of A3: the count in each frame's law, converted to A's units by statement 1 (`toA`), is the one count | `ConservationA3` (= D8 `CountCloses`) | AXIOM A3 (msg_980, item 1) | 1, 4, 5, 6 |
| Momentum at a moment: the pair forces at one moment add to zero | `MomentumAtAMoment` | AXIOM A3 (msg_980, item 1) | 1 |
| Premise 3's clock step `d ln f = g_hold dℓ/c²` | `ClockStep` (D5), `OneBodyPremises.logStep` | the paper's premise 3 | 1, 4, 5, 6, 8 |
| Premise 3's count of a free body let go at rest far away, `γ f = 1` | `OneBodyPremises.count` | the paper's premise 3 | 6 |
| The ruler `1/f`: special relativity at one place between the held and the passing frame | `OneBodyPremises.srClock`, `.srRuler`; `rulerOf` | IMPORT (OB-4); a derivation from the conservation laws has started | 4, 5, 6 (and 7, 8 through `fdrB`) |
| A frame's law of gravity holding a count, `g_hold = G m/r²` | `LawOfGravity` (D6) | the inverse square DERIVED from premise 1 in PROOF-3 (`inverse_square_law`) | 1, 4, 5, 6, 8 |
| The update at every step, `d ln m = −d ln f` | `UpdatedEveryStep`, `OneBodyPremises.update` | statement 1 applied to the count; with the other premises it is A3's count clause (step 1 (d)) | 1, 6 |
| Newton's law far away | `NewtonFarAway` (D12) | OBSERVED | 1, 6 |
| The clock at A's rate far away | `FarNormalized` (D7) | DEFINITION | 1, 4, 6, 8 |
| The one-body exterior extends down to `L`: the closed surface at every `r > L` encloses the complete count, and nothing of the body lies outside `L` | the lower bound `S.L` in OB-6, OB-11, T3.13, T4.13, EC-4's domain | UNTRACED (the point-count setup); on general relativity's side it is Schwarzschild's exterior, IMPORT | 5, 6 (a), 7, 8; step 6 (b) replaces it by any `r₀ ≥ L` |
| Inside `L`: the point count, all of `𝓜` enclosed at every `r > 0` | `schwF`, `schwMetric`, the one law's `|1 − L/r|` | on general relativity's side Schwarzschild's continuation (the paper's Section 7, parts 15 to 17), IMPORT; on the documents' side the comparison is made on the same setup, UNTRACED | 4 (inside), 8 |
| General relativity's conservation `∇_μT^μν = 0` with `G = κT`, and its closed-surface test | `GRConserves`, `grSource`, `ClosedSurfaceTest` | IMPORT, comparison side: stated, never assumed | 2, 3 |
| Einstein's `R_μν`, `G_μν` and (35) to (37) | `ricci`, `einstein`, `GR35`, `GR36r`, `GR36t`, `GR37` | definitions of mathematics (PROOF-1); as equations, IMPORT, comparison side | 3, 4, 5, 6, 7, 8 |

Each step's hypotheses are named in its docstring.
-/

open Filter Topology

namespace Proofs.Spine

open Proofs.KnownFalse
open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.FieldEquations
open Proofs.GRConservation

/-! ## Step 0. The premises for one body at rest -/

/-- **Step 0.** The premises for one body at rest on the exterior `r > r₀`, each a named entry
with its label. They are the inputs of FIELD-1's OB-6 (`oneBody_clock`), one for one, with
OB-6's `S.L` as the lower bound replaced by `r₀`. `OneBodyPremises S S.L …` is OB-6's premise
list exactly; with `r₀ = L` the one-body exterior extends down to `L` (UNTRACED, Step 0's table). -/
structure OneBodyPremises (S : Setting) (r₀ : ℝ) (f g m γ v B : ℝ → ℝ) : Prop where
  /-- P1. The clock rate is a positive real number at every place of the exterior. Mathematics:
  where a clock rate and its logarithm are defined. -/
  pos : ∀ r, r₀ < r → 0 < f r
  /-- P2. Premise 3's count for a body let go at rest far away: it passes the frame held at `r`
  with `e = γ f = 1`. The paper's premise 3. -/
  count : ∀ r, r₀ < r → γ r * f r = 1
  /-- P3. Special relativity at one place, between the held frame and the passing one:
  `γ² (1 − v²/c²) = 1`. IMPORT (OB-4); a derivation from the conservation laws has started. -/
  srClock : ∀ r, r₀ < r → γ r ^ 2 * (1 - v r ^ 2 / S.c ^ 2) = 1
  /-- P4. Special relativity at one place, the ruler: the held frame's radial ruler is `B = γ`,
  the passing frame keeping A's ruler (premise 4). IMPORT (OB-4). With P2 it gives `B = 1/f`. -/
  srRuler : ∀ r, r₀ < r → B r = γ r
  /-- P5. Premise 3's clock step on the held ruler: `d ln f = g_hold dℓ / c²`, `dℓ = B dr`. With
  `B = 1/f` it is PROOF-2's `ClockStep` (OB-5). The paper's premise 3. -/
  logStep : ∀ r, r₀ < r → HasDerivAt (fun x => Real.log (f x)) (g r / S.c ^ 2 * B r) r
  /-- P6. A frame's law of gravity holding a count `m`: `g_hold = G m / r²` (`LawOfGravity`, D6).
  Its inverse square is DERIVED from premise 1 in PROOF-3 (`inverse_square_law`, OB-0). -/
  law : LawOfGravity S m g r₀
  /-- P7. The update at every step: the count in the frame's law changes as every reading of that
  frame does, `d ln m = −d ln f` (`UpdatedEveryStep`). Statement 1 applied to the count (the
  draft's section 11); with P5, P6, P8 and P9 it is A3's count clause (step 1 (d)). -/
  update : UpdatedEveryStep S f g m r₀
  /-- P8. The clock at A's rate far away (`FarNormalized`, D7). DEFINITION. -/
  far : FarNormalized f
  /-- P9. Newton's law far away, which fixes `G` (`NewtonFarAway`, D12). OBSERVED. -/
  newton : NewtonFarAway S g

/-! ## Step 1. The documents' conservation (axiom A3) -/

/-- **Step 1, A3's count clause, for one body.** The complete count as the frame held at `r`
reads it in its law, `m r`, converted to A's units by statement 1 (`toA f r E = f r · E`), is the
one count `𝓜` at every place `r > r₀`. AXIOM A3 (msg_980, item 1). It is PROOF-2's D8
(`conservationA3_iff_countCloses`), a definition: it is a hypothesis or a result, never a Lean
axiom. -/
def ConservationA3 (S : Setting) (f m : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  ∀ r, r₀ < r → toA f r (m r) = S.M

theorem conservationA3_iff_countCloses (S : Setting) (f m : ℝ → ℝ) (r₀ : ℝ) :
    ConservationA3 S f m r₀ ↔ CountCloses S f m r₀ := Iff.rfl

/-- **Step 1, A3's momentum clause.** For a law that gives the force on the body of count `ma` at
`xa` from the body of count `mb` at `xb`, with the counts at one moment: the two forces of every
pair add to zero, so the forces on any set of bodies add to zero at every moment. AXIOM A3
(msg_980, item 1). A definition. -/
def MomentumAtAMoment (force : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ (ma mb : ℝ) (xa xb : ℝ × ℝ), force ma mb xa xb + force mb ma xb xa = 0

/-- **Step 1, the statement.**

* (a) L2.6 `countCloses_iff_law_holds_countRead`: A3's count clause says that the count in each
  frame's law is the count as that frame reads it, `countRead S f r = 𝓜/f`.
* (b) EC-0 with `countCloses_power_iff`: for the law holding `𝓜/fⁿ`, with premise 3's clock
  step, A3's count clause holds exactly when `n = 1`.
* (c) `update_power_forces_one`: the update at every step forces `n = 1` wherever a frame needs
  a force.
* (d) `countCloses_iff_updated`: with the clock step, the law, the clock at A's rate far away and
  Newton's law far away, A3's count clause and the update are one statement.
* (e) `powClock_admissible`: every power `n` meets the clock step, a law of gravity, the clock at
  A's rate far away and Newton's law far away. Those premises leave `n` free.
* (f) L2.10 `countCloses_not_forced`: the static constant meets the same premises and fails A3's
  count clause at every place outside `L`. A3's count clause is not a consequence of them.
* (g) `pairForce_antisymm`, T6.5a `three_point_forces_add_to_zero`: Newton's pair law with the
  counts at one moment meets A3's momentum clause; with two bodies and the count of the potential
  energy between them, the forces at one moment add to zero. -/
def Step1 (S : Setting) : Prop :=
  (∀ (f m : ℝ → ℝ) (r₀ : ℝ), (∀ r, r₀ < r → f r ≠ 0) →
    (ConservationA3 S f m r₀ ↔ ∀ r, r₀ < r → m r = countRead S f r)) ∧
  (∀ (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ), 0 ≤ r₀ → (∀ r, r₀ < r → 0 < f r) →
    ClockStep S f g r₀ → LawOfGravity S (fun r => S.M / f r ^ n) g r₀ →
    (ConservationA3 S f (fun r => S.M / f r ^ n) r₀ ↔ n = 1)) ∧
  (∀ (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ), (∀ r, r₀ < r → 0 < f r) → ClockStep S f g r₀ →
    UpdatedEveryStep S f g (fun r => S.M / f r ^ n) r₀ → (∃ r, r₀ < r ∧ g r ≠ 0) → n = 1) ∧
  (∀ (f g m : ℝ → ℝ) (r₀ : ℝ), 0 ≤ r₀ → (∀ r, r₀ < r → 0 < f r) → ClockStep S f g r₀ →
    LawOfGravity S m g r₀ → FarNormalized f → NewtonFarAway S g →
    (ConservationA3 S f m r₀ ↔ UpdatedEveryStep S f g m r₀)) ∧
  (∀ n : ℕ, (∀ r, ((n : ℝ) + 1) * S.L / 2 < r → 0 < powClock S n r) ∧
    ClockStep S (powClock S n) (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2)
      (((n : ℝ) + 1) * S.L / 2) ∧
    LawOfGravity S (fun r => S.M / powClock S n r ^ n)
      (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2) (((n : ℝ) + 1) * S.L / 2) ∧
    FarNormalized (powClock S n) ∧
    NewtonFarAway S (fun r => S.G * (S.M / powClock S n r ^ n) / r ^ 2)) ∧
  (∃ f g m : ℝ → ℝ, (∀ r, S.L < r → 0 < f r) ∧ ClockStep S f g S.L ∧
    LawOfGravity S m g S.L ∧ FarNormalized f ∧ NewtonFarAway S g ∧
    ∀ r, S.L < r → toA f r (m r) ≠ S.M) ∧
  (∀ G : ℝ, MomentumAtAMoment (pairForce G)) ∧
  (∀ (G m₁ m₂ mU : ℝ) (x₁ x₂ xU : ℝ × ℝ),
    (pairForce G m₁ m₂ x₁ x₂ + pairForce G m₁ mU x₁ xU) +
      (pairForce G m₂ m₁ x₂ x₁ + pairForce G m₂ mU x₂ xU) +
      (pairForce G mU m₁ xU x₁ + pairForce G mU m₂ xU x₂) = 0)

/-- **Step 1.** The documents' conservation: what its count clause picks, that the other premises
do not pick it, and its momentum clause for the pair law at one moment. Hypotheses: those named
inside each clause (premise 3's clock step, the law, the update, the clock at A's rate far away,
Newton's law far away). -/
theorem step1_conservation_A3 (S : Setting) : Step1 S :=
  ⟨fun f m r₀ hf => countCloses_iff_law_holds_countRead S f m r₀ hf,
    fun n f g r₀ hr₀ hpos hstep hlaw =>
      countCloses_power_iff S n f r₀ hpos (exists_clock_ne_one S n f g r₀ hr₀ hstep hlaw),
    fun n f g r₀ hpos hstep hupd hg => update_power_forces_one S n f g r₀ hpos hstep hupd hg,
    fun f g m r₀ hr₀ hpos hstep hlaw hfar hN =>
      countCloses_iff_updated S f g m r₀ hr₀ hpos hstep hlaw hfar hN,
    fun n => powClock_admissible S n,
    countCloses_not_forced S,
    fun G ma mb xa xb => pairForce_antisymm G ma mb xa xb,
    three_point_forces_add_to_zero⟩

/-! ## Step 2. General relativity's conservation (comparison side, IMPORT) -/

/-- **Step 2, the second form: the closed-surface test.** General relativity's test of the total
inside every closed surface, for a squared clock rate `F` in the grid of the frame of the
calculation, with bodies at `X a` of count lengths `Lₐ = 2G𝓜ₐ/c²`: in empty space, off the bodies,
`∇²F = 0`; and far away `|x| (1 − F) → Σₐ Lₐ`, the total. A closed surface reads only the total
inside it. IMPORT, comparison side: stated, never assumed. These are GRC-4's conjuncts (1) and
(3), as one definition. -/
def ClosedSurfaceTest {ι : Type*} [Fintype ι] (Lₐ : ι → ℝ) (X : ι → E3) (F : E3 → ℝ) : Prop :=
  (∀ x, (∀ a, x ≠ X a) → lap3 F x = 0) ∧
    Tendsto (fun x => gridDist x 0 * (1 - F x)) (cocompact E3) (𝓝 (∑ a, Lₐ a))

/-- **Step 2, the statement.** The first form is GRC's `GRConserves κ g T s`: Einstein's equations
`G_μν = κ T_μν` on `s` and `∇_μ T^μν = 0` on `s`, for one metric `g` for every observer, with no
entry in `T` for gravity's own energy. (a) shows it as its two clauses. (b): for the round still
clocks and rulers, every source `T` that `G = κT` reads from the metric is `grSource κ g = G^μν/κ`
(GRC `source_read_still`): the source general relativity's conservation tests is fixed by the one
metric. -/
def Step2 (S : Setting) (κ : ℝ) : Prop :=
  (∀ (g T : X4 → Matrix (Fin 4) (Fin 4) ℝ) (s : Set X4),
    GRConserves κ g T s ↔
      (∀ x ∈ s, ∀ μ ν, einstein g x μ ν = κ * KnownFalse.lower g T x μ ν) ∧
        ∀ x ∈ s, ∀ ν, covDiv g T x ν = 0) ∧
  (∀ (r₀ : ℝ) (N N' N'' B B' B'' : ℝ → ℝ), RoundData N N' N'' B B' B'' r₀ →
    ∀ T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ x ∈ region r₀, ∀ μ ν, einstein (roundMetric S.c N B) x μ ν =
        κ * KnownFalse.lower (roundMetric S.c N B) T x μ ν) →
      ∀ x ∈ region r₀, T x = grSource κ (roundMetric S.c N B) x)

/-- **Step 2.** General relativity's conservation, its first form and what it tests. Hypotheses:
`κ ≠ 0`, and for (b) the round still clock and ruler with two derivatives, neither zero
(`RoundData`). -/
theorem step2_gr_conservation (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) : Step2 S κ :=
  ⟨fun _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ hD T hT x hx =>
      source_read_still κ S.c hκ S.hc.ne' (stillData_of_roundData hD) T x hx (hT x hx)⟩

/-! ## Step 3. General relativity's conservation is wrong: incomplete and violated -/

/-- **Step 3, the statement.** Three conjuncts, each at its exact statement.

1. GRC-3 `gr_definition_of_conservation_incorrect`:
   * incomplete: GRC-1 (for every round still clock and ruler, the source read by `G = κT` meets
     general relativity's conservation, and so does every source read that way: it constrains
     neither the clock nor the ruler), and PROOF-1 (`∇_μT^μν = 0` with the Bianchi identity does not
     give `G = κT`: the content of Einstein's equations is a further premise);
   * violated: it does not imply that the count closes (`¬ GRConservationClosesCount`), the source
     it reads for the static constant's clock is not zero in empty space, the continued form
     inside `L` meets it with source zero and keeps no count (T4.8), the forces at one moment add
     to zero (T6.5) and a force that waits for light changes the momentum (T6.6), and GRC-4.
2. GRC-2 `gr_conservation_passes_where_count_breaks`, all seven conjuncts.
3. GRC-4 in step 2's definition: for every finite arrangement and every dipole `ε ≠ 0`, the dipole
   clock passes `ClosedSurfaceTest`, no frame's law with the counts it reads gives it on the ray
   from the body, and the f · dr clock meets those laws on the same ray.

The scope of "incomplete" is GRC-1's: the round still family (Appendix D of the report, D.1). -/
def Step3 (S : Setting) (κ : ℝ) : Prop :=
  ((∀ (r₀ : ℝ) (N N' N'' B B' B'' : ℝ → ℝ), RoundData N N' N'' B B' B'' r₀ →
      GRConserves κ (roundMetric S.c N B) (grSource κ (roundMetric S.c N B)) (region r₀) ∧
      ∀ T : X4 → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ x ∈ region r₀, ∀ μ ν, einstein (roundMetric S.c N B) x μ ν =
          κ * KnownFalse.lower (roundMetric S.c N B) T x μ ν) →
        GRConserves κ (roundMetric S.c N B) T (region r₀)) ∧
    ¬ ConservationAndBianchiImplyEinstein κ ∧
    ¬ GRConservationClosesCount S κ ∧
    (∀ x ∈ region (S.L / 2), grSource κ (staticMetric S) x 0 0 ≠ 0) ∧
    ((∀ x ∈ shellOn (Set.Ioo 0 S.L), ∀ μ ν, einstein (continuedMetric S) x μ ν = 0) ∧
      GRConserves κ (continuedMetric S) 0 (shellOn (Set.Ioo 0 S.L)) ∧
      ∀ e : ℝ, ¬ ContinuedFormKeepsCount S e) ∧
    (∀ G m₁ m₂ d s : ℝ, 0 < d →
      let x₁ : ℝ × ℝ := (0, 0)
      let xa : ℝ × ℝ := (d, s)
      let xb : ℝ × ℝ := (d, -s)
      let K := G * m₁ * m₂ / d ^ 2
      let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
      pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ = (-(K * q), 0) ∧
      pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb = (K * q, 0) ∧
      (pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁) +
        (pairForce G m₁ (m₂ / 2) x₁ xa + pairForce G m₁ (m₂ / 2) x₁ xb) = 0) ∧
    (∀ G m₁ m₂ d s : ℝ, 0 < G → 0 < m₁ → 0 < m₂ → 0 < d → s ≠ 0 →
      let x₁ : ℝ × ℝ := (0, 0)
      let xa : ℝ × ℝ := (d, s)
      let xb : ℝ × ℝ := (d, -s)
      let K := G * m₁ * m₂ / d ^ 2
      let q := (1 + s ^ 2 / d ^ 2) ^ (-(3 : ℝ) / 2)
      q < 1 ∧
      pairForce G (m₂ / 2) m₁ xa x₁ + pairForce G (m₂ / 2) m₁ xb x₁ +
          pairForce G m₁ m₂ x₁ (d, 0) = (K * (1 - q), 0) ∧
      K * (1 - q) ≠ 0) ∧
    (∀ (ι : Type) [Fintype ι] (Mₐ : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ), ε ≠ 0 →
      (∀ x, (∀ a, x ≠ X a) → lap3 (dipoleClock (countLength S.c S.G Mₐ) X bb ε) x = 0) ∧
      (∀ W : Set E3, IsOpen W → (∀ y ∈ W, ∀ a, y ≠ X a) →
        (∀ y ∈ W, 0 < dipoleClock (countLength S.c S.G Mₐ) X bb ε y) →
        (∀ y ∈ W, 0 < ∑ j, dipoleGrad (countLength S.c S.G Mₐ) X bb ε y j ^ 2) →
        ∀ x ∈ W, lapBeltrami (heldRulers (dipoleClock (countLength S.c S.G Mₐ) X bb ε))
          (dipoleRoot S.c S.G Mₐ X bb ε) x = 0) ∧
      Tendsto (fun x => gridDist x 0 * (1 - dipoleClock (countLength S.c S.G Mₐ) X bb ε x))
        (cocompact E3) (𝓝 (∑ a, countLength S.c S.G Mₐ a)) ∧
      (∀ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
        ¬ CountLawOnRay S.c S.G Mₐ X (dipoleRoot S.c S.G Mₐ X bb ε) gHold (X bb) T) ∧
      (∀ gHold : E3 → E3 →L[ℝ] ℝ,
        ¬ CountLawEverywhere S.c S.G Mₐ X (dipoleRoot S.c S.G Mₐ X bb ε) gHold) ∧
      (∃ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
        CountLawOnRay S.c S.G Mₐ X (fdrRoot S.c S.G Mₐ X) gHold (X bb) T))) ∧
  (GRConserves κ (staticMetric S) (grSource κ (staticMetric S)) (region (S.L / 2)) ∧
    (∀ x ∈ region (S.L / 2), ∀ μ ν, mixedEinstein (staticMetric S) x μ ν =
      if μ = ν then
        ![-(S.L ^ 2 / (4 * x 1 ^ 4)), -(S.L ^ 2 / (4 * x 1 ^ 4)), S.L ^ 2 / (4 * x 1 ^ 4),
          S.L ^ 2 / (4 * x 1 ^ 4)] μ
      else 0) ∧
    (∀ x ∈ region (S.L / 2), grSource κ (staticMetric S) x 0 0 ≠ 0) ∧
    (∀ r, 0 < r → toA (staticClock S) r (staticConstant S r) = S.M - S.M * S.L / (2 * r) ∧
      toA (staticClock S) r (staticConstant S r) ≠ S.M) ∧
    ¬ StaticConstantKeepsCount S ∧
    (∀ x ∈ region (S.L / 2), ¬ CountCloses S (staticClock S) (staticConstant S) (S.L / 2) ∧
      ricci (staticMetric S) x 0 0 ≠ 0) ∧
    ¬ GRConservationClosesCount S κ) ∧
  (∀ (ι : Type) [Fintype ι] (Mₐ : ι → ℝ) (X : ι → E3) (bb : ι) (ε : ℝ), ε ≠ 0 →
    ClosedSurfaceTest (countLength S.c S.G Mₐ) X (dipoleClock (countLength S.c S.G Mₐ) X bb ε) ∧
    (∀ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      ¬ CountLawOnRay S.c S.G Mₐ X (dipoleRoot S.c S.G Mₐ X bb ε) gHold (X bb) T) ∧
    (∃ (T : ℝ) (gHold : E3 → E3 →L[ℝ] ℝ),
      CountLawOnRay S.c S.G Mₐ X (fdrRoot S.c S.G Mₐ X) gHold (X bb) T))

/-- **Step 3.** General relativity's conservation is incomplete and violated. Hypothesis: `κ ≠ 0`.
The rest are inside each conjunct (GRC's statements). -/
theorem step3_gr_conservation_wrong (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) : Step3 S κ := by
  refine ⟨gr_definition_of_conservation_incorrect S κ hκ,
    gr_conservation_passes_where_count_breaks S κ hκ, ?_⟩
  intro ι _ Mₐ X bb ε hε
  obtain ⟨h1, -, h3, h4, -, h6⟩ :=
    closed_surface_test_passes_without_count S.c S.G S.hc.ne' Mₐ X bb ε hε
  exact ⟨⟨h1, h3⟩, h4, h6⟩

/-! ## Step 4. The error is load bearing -/

/-- **Step 4, outside `L`.**

* (1) T3.6 `static_constant_clock`: with the constant `𝓜` in every frame's law, premise 3's clock
  step and the clock at A's rate far away give one clock only, `1 − L/(2r)`.
* (2) `surface_clock_difference` at `x = L/r` (and T3.11): that clock differs from `√(1 − L/r)`
  at every place outside `L`, by exactly `(L/r)²/4` over their sum.
* (3) EC-2 `static_constant_fails_both`: with the constant, A3's count clause fails, and Einstein's
  own `R₀₀ = 0` fails, for the clock and the ruler `1/f` the steps give.
* (4) EC-3 `function_keeps_both`: with the function `𝓜/f` in its place, A3's count clause holds and
  `R₀₀ = 0` holds.
* (5) PROOF-3 `not_updated_count_fails`: a count held at one frame's reading and not updated, read
  where the clock runs at `f₂`, falls short of `𝓜` by exactly `𝓜(1 − e^{−I})`, `I = ln(f₁/f₂)`;
  zero only if `f₁ = f₂`; with the update it counts `𝓜` exactly. -/
def Step4Outside (S : Setting) : Prop :=
  (∀ (r₀ : ℝ) (f g : ℝ → ℝ), 0 ≤ r₀ → ClockStep S f g r₀ →
    LawOfGravity S (staticConstant S) g r₀ → FarNormalized f →
    ∀ r, r₀ < r → f r = staticClock S r) ∧
  (∀ r, S.L < r → fdrClock S r < staticClock S r ∧
    staticClock S r - fdrClock S r = (S.L / r) ^ 2 / 4 / (staticClock S r + fdrClock S r)) ∧
  (∀ (f g : ℝ → ℝ) (r₀ : ℝ), 0 ≤ r₀ → (∀ r, r₀ < r → 0 < f r) → ClockStep S f g r₀ →
    LawOfGravity S (staticConstant S) g r₀ → ∀ x ∈ region r₀,
    ¬ ConservationA3 S f (staticConstant S) r₀ ∧
      ricci (roundMetric S.c f (rulerOf f)) x 0 0 ≠ 0) ∧
  (∀ (f g : ℝ → ℝ) (r₀ : ℝ), 0 ≤ r₀ → (∀ r, r₀ < r → 0 < f r) → ClockStep S f g r₀ →
    LawOfGravity S (countRead S f) g r₀ → ∀ x ∈ region r₀,
    ConservationA3 S f (countRead S f) r₀ ∧
      ricci (roundMetric S.c f (rulerOf f)) x 0 0 = 0) ∧
  (∀ f₁ f₂ : ℝ, 0 < f₁ → 0 < f₂ →
    S.M - f₂ * (S.M / f₁) = S.M * (1 - Real.exp (-Real.log (f₁ / f₂))) ∧
    (S.M - f₂ * (S.M / f₁) = 0 ↔ f₁ = f₂) ∧
    (f₂ ≤ f₁ → S.M * Real.log (f₁ / f₂) - S.M * Real.log (f₁ / f₂) ^ 2 / 2 ≤
        S.M - f₂ * (S.M / f₁) ∧ S.M - f₂ * (S.M / f₁) ≤ S.M * Real.log (f₁ / f₂)) ∧
    f₂ * (S.M / f₂) = S.M)

/-- **Step 4, inside `L`.** Schwarzschild's one metric with one constant, continued across `L`
(comparison side), against the one law with the count each frame reads, on the same point-count
setup (Step 0's table).

* (1) T4.1 `continued_no_frame_at_rest`: in the continued form no frame can be held at rest inside
  `L`, no real clock rate reads the count as `𝓜/f`, and no multiple of `ξ` is a four-velocity.
* (2) T4.8 `schwarzschild_continuation_keeps_no_count`: the continued form keeps no count.
  T4.4 `continued_law_count_unit_ruler`, at every single place inside `L`: with the ruler at the
  real size of the clock rate, the count along the continued law is `√(e² + 2(L/r − 1))`, above
  `e`. (T4.8's form for every ruler uses places arbitrarily near `r = 0`; T4.4 uses one place.)
* (3) T6.1 `continued_minus_one_law`: the squared speeds of the continued law and of the one law
  differ by exactly `2c²(L/r − 1)`, which is positive at every place inside `L`.
* (4) T4.12 `one_law_turn`: the one law turns the body at `L/(1 + e²)`, where the continued law
  still has `(dr/dτ)²/c² = 2e²`.
* (5) T4.10 `one_law_keeps_count`: on both sides of `L`, with each frame's ruler at the real size
  of its clock rate and special relativity at one place, the one law keeps the count,
  `γ √|1 − L/r| = e`. -/
def Step4Inside (S : Setting) : Prop :=
  (∀ r, 0 < r → r < S.L → (¬ ∃ α : ℝ, α ^ 2 * schwF S r = 1) ∧
    (¬ ∃ f : ℝ, f ^ 2 = schwF S r) ∧ ∀ α : ℝ, schwMetric S r (α • xi) (α • xi) ≠ -S.c ^ 2) ∧
  (∀ e : ℝ, ¬ ContinuedFormKeepsCount S e) ∧
  (∀ r e γ v : ℝ, 0 < r → r < S.L → 0 ≤ e → 0 ≤ γ →
    v ^ 2 = S.c ^ 2 * (e ^ 2 - 1 + S.L / r) →
    γ ^ 2 = 1 + v ^ 2 / (S.c ^ 2 * (S.L / r - 1)) →
    γ * Real.sqrt (S.L / r - 1) = Real.sqrt (e ^ 2 + 2 * (S.L / r - 1)) ∧
    e < γ * Real.sqrt (S.L / r - 1)) ∧
  (∀ r e : ℝ, 0 < r → r < S.L →
    S.c ^ 2 * (e ^ 2 - 1 + S.L / r) - S.c ^ 2 * (e ^ 2 - |1 - S.L / r|) =
      2 * S.c ^ 2 * (S.L / r - 1) ∧ 0 < 2 * S.c ^ 2 * (S.L / r - 1)) ∧
  (∀ e : ℝ, 0 < e →
    0 < S.L / (1 + e ^ 2) ∧ S.L / (1 + e ^ 2) < S.L ∧
    e ^ 2 - |1 - S.L / (S.L / (1 + e ^ 2))| = 0 ∧
    e ^ 2 - 1 + S.L / (S.L / (1 + e ^ 2)) = 2 * e ^ 2) ∧
  (∀ r e γ v : ℝ, 0 < r → r ≠ S.L → 0 ≤ e → 0 ≤ γ →
    v ^ 2 = S.c ^ 2 * (e ^ 2 - |1 - S.L / r|) →
    γ ^ 2 = 1 + v ^ 2 / (S.c ^ 2 * |1 - S.L / r|) → γ * Real.sqrt |1 - S.L / r| = e)

/-- **Step 4, the statement.** -/
def Step4 (S : Setting) : Prop := Step4Outside S ∧ Step4Inside S

theorem step4_outside (S : Setting) : Step4Outside S := by
  have hL := L_pos S
  refine ⟨(static_constant_clock S).2, ?_, ?_, ?_, fun f₁ f₂ h₁ h₂ => not_updated_count_fails S f₁ f₂ h₁ h₂⟩
  · intro r hr
    have hr0 : 0 < r := hL.trans hr
    have hx0 : 0 < S.L / r := div_pos hL hr0
    have hx1 : S.L / r < 1 := (div_lt_one hr0).mpr hr
    obtain ⟨h1, -⟩ := surface_clock_difference (S.L / r) hx0 hx1
    have e0 : surfaceClock 0 (S.L / r) = staticClock S r := by
      rw [surface_clock_zero]
      unfold staticClock
      ring
    have e1 : surfaceClock 1 (S.L / r) = fdrClock S r := by
      rw [surface_clock_one]
      rfl
    rw [e0, e1] at h1
    exact ⟨static_constant_clock_differs S r hr, h1⟩
  · intro f g r₀ hr₀ hpos hstep hlaw x hx
    exact static_constant_fails_both S f g r₀ hr₀ hpos hstep hlaw x hx
  · intro f g r₀ hr₀ hpos hstep hlaw x hx
    exact function_keeps_both S f g r₀ hr₀ hpos hstep hlaw x hx

theorem step4_inside (S : Setting) : Step4Inside S := by
  have hc := S.hc
  refine ⟨fun r h0 hL => continued_no_frame_at_rest S r h0 hL,
    fun e => schwarzschild_continuation_keeps_no_count S e,
    fun r e γ v h0 hL he hγ hcont hSR =>
      continued_law_count_unit_ruler S r e γ v h0 hL he hγ hcont hSR,
    ?_, fun e he => one_law_turn S e he,
    fun r e γ v h0 hr he hγ hlaw hSR => one_law_keeps_count S r e γ v h0 hr he hγ hlaw hSR⟩
  intro r e h0 hL
  refine ⟨Proofs.KnownFalse.HiddenStaticConstant.continued_minus_one_law S r e h0 hL, ?_⟩
  exact mul_pos (mul_pos two_pos (pow_pos hc 2)) (inside_pos S r h0 hL)

/-- **Step 4.** The error is load bearing: each result listed in `Step4Outside` and `Step4Inside`
that general relativity reaches with the constant (the clock `1 − L/(2r)` with `R₀₀ ≠ 0` and the
count broken; inside `L`, no frame at rest, no count kept, the body not turning) goes with the
constant, and with the function `𝓜/f` in its place the count is kept (EC-3 outside `L`, T4.10 on
both sides). No hypothesis beyond those inside each clause. -/
theorem step4_error_load_bearing (S : Setting) : Step4 S :=
  ⟨step4_outside S, step4_inside S⟩

/-! ## Step 5. General relativity corrected agrees with A3 -/

/-- **Step 5, the statement.**

* (a) OB-13 `ricci00_every_power`: for the law holding `𝓜/fⁿ`, with premise 3's clock step and the
  ruler `1/f`, `R₀₀ = (1 − n) c² (G𝓜/c²)² f² / (f²ⁿ r⁴)`.
* (b) EC-1 `count_closes_iff_einstein_vacuum`: A3's count clause holds exactly when Einstein's own
  `R₀₀ = 0` holds.
* (c) EC-4 `einstein_corrected`: the clock `√(1 − L/r)` with the ruler `1/f` meets every component
  of `R_μν = 0` outside `L`, A3's count clause holds there, and the constant cannot keep the
  count. -/
def Step5 (S : Setting) : Prop :=
  (∀ (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ), 0 ≤ r₀ → (∀ r, r₀ < r → 0 < f r) → ClockStep S f g r₀ →
    LawOfGravity S (fun r => S.M / f r ^ n) g r₀ → ∀ x ∈ region r₀,
    ricci (roundMetric S.c f (rulerOf f)) x 0 0 =
      (1 - (n : ℝ)) * S.c ^ 2 * (S.G * S.M / S.c ^ 2) ^ 2 * f (x 1) ^ 2 /
        ((f (x 1) ^ n) ^ 2 * x 1 ^ 4)) ∧
  (∀ (n : ℕ) (f g : ℝ → ℝ) (r₀ : ℝ), 0 ≤ r₀ → (∀ r, r₀ < r → 0 < f r) → ClockStep S f g r₀ →
    LawOfGravity S (fun r => S.M / f r ^ n) g r₀ → ∀ x ∈ region r₀,
    (ConservationA3 S f (fun r => S.M / f r ^ n) r₀ ↔
      ricci (roundMetric S.c f (rulerOf f)) x 0 0 = 0)) ∧
  ((∀ x ∈ region S.L, ∀ μ ν, ricci (roundMetric S.c (fdrClock S) (fdrB S)) x μ ν = 0) ∧
    ConservationA3 S (fdrClock S) (countRead S (fdrClock S)) S.L ∧
    ¬ StaticConstantKeepsCount S)

/-- **Step 5.** General relativity corrected (the function in the place of the constant) agrees
with A3. Hypotheses: inside each clause (premise 3's clock step, the law holding `𝓜/fⁿ`, the
ruler `1/f`). -/
theorem step5_gr_corrected (S : Setting) : Step5 S :=
  ⟨fun n f g r₀ hr₀ hpos hstep hlaw x hx =>
      (ricci00_every_power S n f g r₀ hr₀ hpos hstep hlaw x hx).1,
    fun n f g r₀ hr₀ hpos hstep hlaw x hx =>
      count_closes_iff_einstein_vacuum S n f g r₀ hr₀ hpos hstep hlaw x hx,
    einstein_corrected S⟩

/-! ## Step 6. The conservation derivation agrees with (5) -/

/-- The Christoffel symbols at a place depend only on the metric near it. Mathematics. -/
theorem christoffel_congr {g g' : X4 → Matrix (Fin 4) (Fin 4) ℝ} {y : X4} (h : g =ᶠ[𝓝 y] g')
    (a m n : Fin 4) : christoffel g y a m n = christoffel g' y a m n := by
  have hy : g y = g' y := h.eq_of_nhds
  have hpd : ∀ k b d, pd k (fun z => g z b d) y = pd k (fun z => g' z b d) y := by
    intro k b d
    apply pd_congr
    filter_upwards [h] with z hz
    rw [hz]
  unfold christoffel metricInv
  simp only [hpd, hy]

/-- The Ricci tensor at a place depends only on the metric on an open set around it.
Mathematics. -/
theorem ricci_congr_on {g g' : X4 → Matrix (Fin 4) (Fin 4) ℝ} {s : Set X4} (hs : IsOpen s)
    (heq : ∀ y ∈ s, g y = g' y) {x : X4} (hx : x ∈ s) (μ ν : Fin 4) :
    ricci g x μ ν = ricci g' x μ ν := by
  have hev : ∀ y ∈ s, g =ᶠ[𝓝 y] g' := fun y hy => by
    filter_upwards [hs.mem_nhds hy] with z hz using heq z hz
  have hch : ∀ a m n, (fun y => christoffel g y a m n) =ᶠ[𝓝 x]
      (fun y => christoffel g' y a m n) := by
    intro a m n
    filter_upwards [hs.mem_nhds hx] with y hy using christoffel_congr (hev y hy) a m n
  have hch0 : ∀ a m n, christoffel g x a m n = christoffel g' x a m n :=
    fun a m n => christoffel_congr (hev x hx) a m n
  have hpd : ∀ k a m n, pd k (fun y => christoffel g y a m n) x =
      pd k (fun y => christoffel g' y a m n) x :=
    fun k a m n => pd_congr (hch a m n) k
  unfold ricci riemann
  simp only [hpd, hch0]

/-- Two round still metrics whose clocks and rulers agree at every `r > r₀` agree on the region
`r > r₀`. -/
theorem roundMetric_eqOn (c : ℝ) (N B N₂ B₂ : ℝ → ℝ) (r₀ : ℝ)
    (hN : ∀ r, r₀ < r → N r = N₂ r) (hB : ∀ r, r₀ < r → B r = B₂ r) :
    ∀ y ∈ region r₀, roundMetric c N B y = roundMetric c N₂ B₂ y := by
  intro y hy
  simp only [roundMetric, hN (y 1) hy.1, hB (y 1) hy.1]

/-- OB-6 on any exterior `r > r₀` with `r₀ ≥ L`: the premises give `F = f² = 1 − L/r`,
`B = 1/f`, `f B = 1`, the count `𝓜/f`, and the clock and ruler `fdrClock`, `fdrB` of step 5.
The proof is OB-6's, with T3.13's uniqueness run on `(r₀, ∞)`. -/
theorem oneBody_exterior (S : Setting) (r₀ : ℝ) (hr₀ : S.L ≤ r₀) (f g m γ v B : ℝ → ℝ)
    (hP : OneBodyPremises S r₀ f g m γ v B) :
    ∀ r, r₀ < r → f r ^ 2 = 1 - S.L / r ∧ B r = 1 / f r ∧ f r * B r = 1 ∧ m r = S.M / f r ∧
      f r = fdrClock S r ∧ B r = fdrB S r ∧ m r = countRead S (fdrClock S) r := by
  have hL := L_pos S
  have hr₀0 : 0 ≤ r₀ := hL.le.trans hr₀
  have hrul := ruler_from_two_integrals S.c S.hc f γ v B r₀ hP.pos hP.count hP.srClock
    hP.srRuler
  have hB : ∀ r, r₀ < r → B r = 1 / f r := fun r hr => (hrul r hr).2.2.1
  have hstep := clockStep_of_ruler S f g B r₀ hP.pos hP.logStep hB
  have hcl := update_yields_countCloses S f g m r₀ hr₀0 hP.pos hstep hP.update hP.law hP.far
    hP.newton
  have hm := (countCloses_iff_law_holds_countRead S f m r₀ (fun r hr => (hP.pos r hr).ne')).mp hcl
  have hF : ∀ r, r₀ < r → f r ^ 2 = 1 - S.L / r := by
    apply eqOn_of_hasDerivAt_of_tendsto r₀ 1 (fun r => f r ^ 2) (fun r => 1 - S.L / r)
      (fun r => S.L / r ^ 2)
    · intro r hr
      have hr0 : 0 < r := lt_of_le_of_lt hr₀0 hr
      have hfr := (hP.pos r hr).ne'
      have hc := S.hc.ne'
      have h := (hstep r hr).pow 2
      convert h using 1
      rw [hP.law r hr, hm r hr]
      simp only [countRead, Setting.L]
      field_simp
      ring
    · intro r hr
      exact hasDerivAt_one_sub_div S.L r (lt_of_le_of_lt hr₀0 hr).ne'
    · simpa using hP.far.pow 2
    · have h : Tendsto (fun r : ℝ => 1 - S.L / r) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using h
  intro r hr
  have hrL : S.L < r := lt_of_le_of_lt hr₀ hr
  have hfe : f r = fdrClock S r := derived_clock_eq S f r hrL (hP.pos r hr) (hF r hr)
  refine ⟨hF r hr, hB r hr, (hrul r hr).2.2.2, hm r hr, hfe, ?_, ?_⟩
  · rw [hB r hr, hfe]
    rfl
  · rw [hm r hr]
    unfold countRead
    rw [hfe]

/-- The derived clock and ruler themselves meet `R_μν = 0` on the exterior `r > r₀ ≥ L`: they
equal `fdrClock` and `fdrB` there (`oneBody_exterior`), and the Ricci tensor at a place depends
only on the metric around it. -/
theorem oneBody_exterior_ricci_zero (S : Setting) (r₀ : ℝ) (hr₀ : S.L ≤ r₀)
    (f g m γ v B : ℝ → ℝ) (hP : OneBodyPremises S r₀ f g m γ v B) :
    ∀ x ∈ region r₀, ∀ μ ν, ricci (roundMetric S.c f B) x μ ν = 0 := by
  have h := oneBody_exterior S r₀ hr₀ f g m γ v B hP
  intro x hx μ ν
  have heq := roundMetric_eqOn S.c f B (fdrClock S) (fdrB S) r₀
    (fun r hr => (h r hr).2.2.2.2.1) (fun r hr => (h r hr).2.2.2.2.2.1)
  rw [ricci_congr_on (isOpen_region r₀) heq hx μ ν]
  exact fdr_ricci_zero S x ⟨lt_of_le_of_lt hr₀ hx.1, hx.2.1, hx.2.2⟩ μ ν

/-- The premises are met, on every exterior `r > r₀ ≥ L`, by the f · dr clock `√(1 − L/r)` with
the holding acceleration `G (𝓜/f)/r²`, the count `𝓜/f`, `γ = B = 1/f` and `v = c √(L/r)`. So
step 6 is not empty. -/
theorem oneBodyPremises_met (S : Setting) (r₀ : ℝ) (hr₀ : S.L ≤ r₀) :
    ∃ f g m γ v B : ℝ → ℝ, OneBodyPremises S r₀ f g m γ v B := by
  have hL := L_pos S
  have hc := S.hc.ne'
  have hpos : ∀ r, r₀ < r → 0 < fdrClock S r := fun r hr =>
    fdrClock_pos S r (lt_of_le_of_lt hr₀ hr)
  have hstep : ClockStep S (fdrClock S) (fun r => S.G * countRead S (fdrClock S) r / r ^ 2) r₀ :=
    fun r hr => (function_clock S).1.1 r (lt_of_le_of_lt hr₀ hr)
  refine ⟨fdrClock S, fun r => S.G * countRead S (fdrClock S) r / r ^ 2,
    countRead S (fdrClock S), fun r => 1 / fdrClock S r, fun r => S.c * Real.sqrt (S.L / r),
    fun r => 1 / fdrClock S r, ?_⟩
  refine ⟨hpos, ?_, ?_, fun r _ => rfl, ?_, fun r _ => rfl,
    function_is_updated S (fdrClock S) _ r₀ hpos hstep, tendsto_fdrClock S, ?_⟩
  · intro r hr
    have hne := (hpos r hr).ne'
    show 1 / fdrClock S r * fdrClock S r = 1
    exact one_div_mul_cancel hne
  · intro r hr
    have hrL : S.L < r := lt_of_le_of_lt hr₀ hr
    have hr0 : 0 < r := hL.trans hrL
    have hne := (hpos r hr).ne'
    have hsq : Real.sqrt (S.L / r) ^ 2 = S.L / r := Real.sq_sqrt (div_pos hL hr0).le
    have hf2 := fdrClock_sq S r hrL
    show (1 / fdrClock S r) ^ 2 * (1 - (S.c * Real.sqrt (S.L / r)) ^ 2 / S.c ^ 2) = 1
    have e1 : (S.c * Real.sqrt (S.L / r)) ^ 2 / S.c ^ 2 = S.L / r := by
      rw [mul_pow, hsq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)
    rw [e1, ← hf2, one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hne)]
  · intro r hr
    have hne := (hpos r hr).ne'
    show HasDerivAt (fun x => Real.log (fdrClock S x))
      (S.G * countRead S (fdrClock S) r / r ^ 2 / S.c ^ 2 * (1 / fdrClock S r)) r
    rw [mul_one_div]
    exact (hstep r hr).log hne
  · unfold NewtonFarAway
    have h1 : Tendsto (fun r => S.G * (S.M / fdrClock S r)) atTop (𝓝 (S.G * (S.M / 1))) :=
      ((tendsto_const_nhds (x := S.M)).div (tendsto_fdrClock S) one_ne_zero).const_mul S.G
    rw [div_one] at h1
    refine (tendsto_congr' ?_).mp h1
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [countRead]
    field_simp

/-- **Step 6, the statement.**

* (a) OB-6 `oneBody_clock` and OB-11 `oneBody_ricci_zero` at their exact statements, on `r > L`:
  `F = f² = 1 − L/r`, `B = 1/f`, `f B = 1`, the count `𝓜/f`; the clock and ruler are step 5's
  `fdrClock` and `fdrB`; and their `R_μν` is zero.
* (b) The same on every exterior `r > r₀ ≥ L` (`oneBody_exterior`), with A3's count clause
  holding there and `R_μν = 0` for the derived clock and ruler themselves
  (`oneBody_exterior_ricci_zero`).
* (c) The premises are met on every such exterior (`oneBodyPremises_met`). -/
def Step6 (S : Setting) : Prop :=
  (∀ f g m γ v B : ℝ → ℝ, OneBodyPremises S S.L f g m γ v B →
    (∀ r, S.L < r → f r ^ 2 = 1 - S.L / r ∧ B r = 1 / f r ∧ f r * B r = 1 ∧ m r = S.M / f r) ∧
    (∀ r, S.L < r → f r = fdrClock S r ∧ B r = fdrB S r) ∧
    ∀ x ∈ region S.L, ∀ μ ν, ricci (roundMetric S.c (fdrClock S) (fdrB S)) x μ ν = 0) ∧
  (∀ r₀ : ℝ, S.L ≤ r₀ → ∀ f g m γ v B : ℝ → ℝ, OneBodyPremises S r₀ f g m γ v B →
    (∀ r, r₀ < r → f r ^ 2 = 1 - S.L / r ∧ B r = 1 / f r ∧ f r * B r = 1 ∧ m r = S.M / f r ∧
      f r = fdrClock S r ∧ B r = fdrB S r ∧ m r = countRead S (fdrClock S) r) ∧
    ConservationA3 S f m r₀ ∧
    ∀ x ∈ region r₀, ∀ μ ν, ricci (roundMetric S.c f B) x μ ν = 0) ∧
  (∀ r₀ : ℝ, S.L ≤ r₀ → ∃ f g m γ v B : ℝ → ℝ, OneBodyPremises S r₀ f g m γ v B)

/-- **Step 6.** The conservation derivation gives step 5's clock and ruler, and `R_μν = 0`, as a
result. Hypotheses: `OneBodyPremises` (Step 0, P1 to P9) on the exterior. -/
theorem step6_conservation_derivation (S : Setting) : Step6 S := by
  refine ⟨fun f g m γ v B hP => ⟨oneBody_clock S f g m γ v B hP.pos hP.count hP.srClock
      hP.srRuler hP.logStep hP.law hP.update hP.far hP.newton,
    oneBody_ricci_zero S f g m γ v B hP.pos hP.count hP.srClock hP.srRuler hP.logStep hP.law
      hP.update hP.far hP.newton⟩, ?_, oneBodyPremises_met S⟩
  intro r₀ hr₀ f g m γ v B hP
  have h := oneBody_exterior S r₀ hr₀ f g m γ v B hP
  refine ⟨h, ?_, oneBody_exterior_ricci_zero S r₀ hr₀ f g m γ v B hP⟩
  intro r hr
  rw [(h r hr).2.2.2.1]
  exact toA_countRead S f r (hP.pos r hr).ne'

/-! ## Step 7. The curvature derivation agrees with (5) -/

/-- **Step 7, the statement.** For the f · dr clock `√(1 − L/r)` and ruler `1/f` of step 5:

* (a) OB-9 `fdr_curvatures`: `C_r = −L/r³`, `C_θ = L/(2r³)`, `K_rθ = −L/(2r³)`, `K_θφ = L/r³`.
* (b) CF-4 `fdr_curvature_form`: `C₁ + C₂ + C₃ = 0`; `K_na + K_nb − C_n = 0` along and across the
  radius; `K₁₂ + K₁₃ + K₂₃ = 0`.
* (c) CF-5 `fdr_satisfies_GR_vacuum`: general relativity's (35), (36) in both directions and (37)
  with every source zero hold, as properties of the result.
* (d) CF-1 `round_vacuum_iff` for this clock and ruler: at every place outside `L`, step 5's
  `R_μν = 0` is exactly (35) and (36) with every source zero, in the draft's curvatures. -/
def Step7 (S : Setting) : Prop :=
  (∀ r, S.L < r →
    Cr (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) r = -S.L / r ^ 3 ∧
    Cth (fdrClock S) (fdrN' S) (fdrB S) r = S.L / (2 * r ^ 3) ∧
    Krth (fdrB S) (fdrB' S) r = -S.L / (2 * r ^ 3) ∧
    Kthph (fdrB S) r = S.L / r ^ 3) ∧
  (∀ r, S.L < r →
    Cr (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) r +
        2 * Cth (fdrClock S) (fdrN' S) (fdrB S) r = 0 ∧
    2 * Krth (fdrB S) (fdrB' S) r - Cr (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) r = 0 ∧
    Krth (fdrB S) (fdrB' S) r + Kthph (fdrB S) r - Cth (fdrClock S) (fdrN' S) (fdrB S) r = 0 ∧
    2 * Krth (fdrB S) (fdrB' S) r + Kthph (fdrB S) r = 0) ∧
  (∀ r, S.L < r →
    GR35 S.c S.G (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) 0 0 r ∧
    GR36r S.c S.G (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) 0 0 0 r ∧
    GR36t S.c S.G (fdrClock S) (fdrN' S) (fdrB S) (fdrB' S) 0 0 0 r ∧
    GR37 S.c S.G (fdrB S) (fdrB' S) 0 r) ∧
  (∀ x ∈ region S.L,
    (∀ μ ν, ricci (roundMetric S.c (fdrClock S) (fdrB S)) x μ ν = 0) ↔
      (Cr (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) (x 1) +
          2 * Cth (fdrClock S) (fdrN' S) (fdrB S) (x 1) = 0 ∧
        2 * Krth (fdrB S) (fdrB' S) (x 1) -
          Cr (fdrClock S) (fdrN' S) (fdrN'' S) (fdrB S) (fdrB' S) (x 1) = 0 ∧
        Krth (fdrB S) (fdrB' S) (x 1) + Kthph (fdrB S) (x 1) -
          Cth (fdrClock S) (fdrN' S) (fdrB S) (x 1) = 0))

/-- **Step 7.** The curvature derivation: the curvatures of step 5's clock and ruler, (35) to
(37) as properties of them, and their tie to step 5's `R_μν = 0`. No hypothesis beyond `r > L`. -/
theorem step7_curvature_derivation (S : Setting) : Step7 S :=
  ⟨fun r hr => fdr_curvatures S r hr, fun r hr => fdr_curvature_form S r hr,
    fun r hr => fdr_satisfies_GR_vacuum S r hr,
    fun x hx => round_vacuum_iff S.c (fdr_roundData S) S.hc.ne' x hx⟩

/-! ## Step 8. Schwarzschild's solution -/

/-- **Step 8, the statement.**

* (a) T5.1 `schwarzschild_holding_acceleration_carries_function`: in Schwarzschild's solution,
  with its one constant `𝓜`, the frame held at `r` has `g_hold = G (𝓜/N)/r²`: the law with the
  count that frame reads.
* (b) T5.2 `schwarzschild_violates_static_constant`: at every `r > L` the solution's frames do not
  hold the static constant in their law, `G𝓜/r² < g_hold`.
* (c) T5.3 `exterior_agreement_is_the_function`: the solution meets the f · dr premises with the
  function, equals `√(1 − L/r)` with `B = 1/f`, and fails the constant's law.
* (d) T4.13 `schwarzschild_lines_from_count`: the lines of the solution that are kept, `N B = 1`
  and `N² = 1 − L/r`, from the count.
* (e) GRC `continued_einstein_zero`: inside `L` the continued form's Einstein tensor is zero:
  general relativity's own equations accept it there with no source.
* (f) Step 4's inside-`L` results. -/
def Step8 (S : Setting) : Prop :=
  (∀ r, S.L < r → schwGHold S r = S.G * countRead S (schwN S) r / r ^ 2) ∧
  (∀ r, S.L < r → S.G * staticConstant S r / r ^ 2 < schwGHold S r) ∧
  (ClockStep S (schwN S) (schwGHold S) S.L ∧
    LawOfGravity S (countRead S (schwN S)) (schwGHold S) S.L ∧
    FarNormalized (schwN S) ∧
    (∀ r, S.L < r → schwN S r = fdrClock S r ∧ schwB S r = 1 / fdrClock S r) ∧
    ¬ LawOfGravity S (staticConstant S) (schwGHold S) S.L) ∧
  (∀ f g : ℝ → ℝ, (∀ r, S.L < r → 0 < f r) → ClockStep S f g S.L →
    LawOfGravity S (countRead S f) g S.L → FarNormalized f →
    ∀ r, S.L < r → f r * (1 / f r) = 1 ∧ f r ^ 2 = schwF S r) ∧
  (∀ x ∈ shellOn (Set.Ioo 0 S.L), ∀ μ ν, einstein (continuedMetric S) x μ ν = 0) ∧
  Step4Inside S

/-- **Step 8.** Schwarzschild's solution: outside `L` it carries the function, and inside `L` its
continuation, which general relativity's equations accept, keeps no count, where the one law with
the function keeps it. Hypotheses: for (d), premise 3's clock step, the law with the count each
frame reads and the clock at A's rate far away, on `r > L`. -/
theorem step8_schwarzschild (S : Setting) : Step8 S :=
  ⟨fun r hr => schwarzschild_holding_acceleration_carries_function S r hr,
    fun r hr => schwarzschild_violates_static_constant S r hr,
    exterior_agreement_is_the_function S,
    fun f g hpos hstep hlaw hfar => schwarzschild_lines_from_count S f g hpos hstep hlaw hfar,
    continued_einstein_zero S,
    step4_inside S⟩

/-! ## The headline -/

/-- **The headline, `gr_corrected_spine`.** For one body at rest, outside `L` (and inside `L` for
step 4's and step 8's parts), with `κ ≠ 0`: the eight steps hold together.

1. The documents' conservation (A3): its count clause picks the law with the count each frame
   reads, and the other premises do not pick it; its momentum clause holds for forces at one
   moment.
2. General relativity's conservation: its source is read from one metric.
3. General relativity's conservation is incomplete (it holds for every round still clock and
   ruler; with the Bianchi identity it does not give Einstein's equations) and violated (it holds
   where the count breaks).
4. The error is load bearing: what general relativity reaches with the constant goes with the
   constant, and the function keeps the count.
5. General relativity corrected agrees with A3: the count closes exactly when `R₀₀ = 0`, and the
   clock `√(1 − L/r)` with the ruler `1/f` meets `R_μν = 0`.
6. The conservation derivation gives that clock and ruler, and `R_μν = 0`, as a result.
7. The curvature derivation gives the same curvatures, with (35) to (37) as properties.
8. Schwarzschild's solution carries the function outside `L`; its continuation inside `L` keeps
   no count. -/
theorem gr_corrected_spine (S : Setting) (κ : ℝ) (hκ : κ ≠ 0) :
    Step1 S ∧ Step2 S κ ∧ Step3 S κ ∧ Step4 S ∧ Step5 S ∧ Step6 S ∧ Step7 S ∧ Step8 S :=
  ⟨step1_conservation_A3 S, step2_gr_conservation S κ hκ, step3_gr_conservation_wrong S κ hκ,
    step4_error_load_bearing S, step5_gr_corrected S, step6_conservation_derivation S,
    step7_curvature_derivation S, step8_schwarzschild S⟩

/-! ## Not yet in the spine

* **Several bodies.** The spine has no several-body step. The several-body sum on file (FIELD-1
  `SeveralBodies`, SB-1 to SB-4, `pointSum`) carries each body's point-count clock `1 − L/r` in
  to `r = 0`. That premise is the problem: the documents' forces contradict it, because the force
  at a body's centre is defined and zero (the rulers' R5, checked, as relayed by the session lead;
  in Lean, at first order in `G`, PROOF-3's `bodyForce_bound`: for a round body of bounded density
  the acceleration `m(r)/r²` is at most `K r/3` and goes to zero at the centre). The author stopped
  the region restatement (msg_984, as relayed: "Stop this proof. Our forces do shows that the the
  force at r=0 is defined. Right now, we need to work on the premises. Otherwise, bad physics is
  propagating into our work."). GRC-4, inside step 3, uses the sum only as general relativity's
  test sees it and, for the count, only along a ray far from the bodies; the rulers between two
  bodies (R7) are under check.
* **Special relativity at one place** (P3, P4; OB-4's ruler `1/f`) is an IMPORT here. A derivation
  from the conservation laws has started; it is not in the spine.
* **The exterior down to `L`, and the point count inside `L`** (Step 0's table) are UNTRACED on
  the documents' side. Step 6 (b) removes the first for the derivation. Step 4's and step 8's
  inside-`L` parts compare the two on Schwarzschild's own point-count setup; T4.8's form for every
  ruler uses places arbitrarily near `r = 0` (T4.5).
-/

/-! ## Axioms -/

#print axioms conservationA3_iff_countCloses
#print axioms step1_conservation_A3
#print axioms step2_gr_conservation
#print axioms step3_gr_conservation_wrong
#print axioms step4_outside
#print axioms step4_inside
#print axioms step4_error_load_bearing
#print axioms step5_gr_corrected
#print axioms christoffel_congr
#print axioms ricci_congr_on
#print axioms roundMetric_eqOn
#print axioms oneBody_exterior
#print axioms oneBody_exterior_ricci_zero
#print axioms oneBodyPremises_met
#print axioms step6_conservation_derivation
#print axioms step7_curvature_derivation
#print axioms step8_schwarzschild
#print axioms gr_corrected_spine

end Proofs.Spine
