import Mathlib
import Proofs.General.CircumstancesCounterexamples

/-!
# General/CircumstancesInertia: the inertia clause in every direction, with the off totals

Module `Proofs.General.CircumstancesInertia`, beside `Proofs.General.CircumstancesCounterexamples`,
whose `variable_every_direction` it calls. Imports Mathlib and that module only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (the premise of general relativity this touches, as general relativity holds it; IMPORT, comparison side, never a premise here): Einstein writes the amount of energy of a source as ONE number, fixed at infinite distance and the same for every observer (`GR_PROMPT.md` section 1, "His amount"); carried to observers in relative motion, one fixed number for each body's energy keeps a momentum balance kept on one platform only when nothing is exchanged (`fixed_number_balance_kept_iff_nothing_exchanged`, `General/CircumstancesCounterexamples.lean`). Where it stops holding: `inertia_clause_every_direction` keeps both balances, the off parts included, for the observers moving at every `V` in every direction, with each part's amount as those observers read it (`E₀ γ`), not one fixed number. The burden is on the premise; agreement with general relativity is never a result.

* **`inertia_clause_every_direction`** (register row R631, WRITE, card
  `proof_cards\R631_inertia_clause_every_direction.md`; the statement frozen in `plan\FROZEN.json`
  from `patterns_codex2\freeze_prep_5\FP5_Gemini.lean`). The namespace and the `open` lines are those
  of the frozen file (its namespace `Proofs.General.CircumstancesCounterexamples` is opened here).
-/

open Filter Topology

namespace Proofs.General.CircumstancesInertia

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.Clock
open Proofs.General.Motion
open Proofs.General.Scale
open Proofs.SR.FromConservation
open Proofs.General.CircumstancesCounterexamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The inertia clause in every direction, with the off totals** (card R631; the gate's
REWRITE: `variable_every_direction` with the off totals, one line). For every `κ ≥ 0`, every `χ ≠ 0`,
every two finite families of on parts (rest energies `E₀`, `E₀'`, velocities `w`, `w'` below the
ceiling, in every direction) whose energy and momentum balances hold, every two families of off parts
`S₀`, `S₀'` with equal totals, and every `V` below the ceiling: for the observers moving at `V`, the
totals with the off parts added are equal, and the momentum balance of the on parts holds.

Inputs (card R631, labelled): `κ ≥ 0`, `χ` (the card reads `chi = kappa`; the frozen statement holds
for every `χ ≠ 0`, which includes `χ = κ`); the on parts with velocities `w`, `w'` (every direction)
and the off parts `S₀`, `S₀'`; `hE`, `hP` the on parts' balances; `hoff` `Σ S₀ = Σ S₀'`; `V` with
`κ|V|² < 1`. The labels of `hE`, `hP` are those of `variable_every_direction` (the energy `E₀ γ` and
the momentum, SA-5 with A3-M; IMPORT reduced); the rest mathematics. Anchor: mathematics.

Pseudo code (card `proof_cards\R631_inertia_clause_every_direction.md`, word for word):
  1. call variable_every_direction (CircumstancesCounterexamples.lean:1420) with E0 = S1, chi = kappa
  2. energy: rewrite with Finset.sum_add_distrib, its first conjunct and hoff
  3. momentum: its second conjunct

The proof follows these steps; step 1 is called with the statement's `χ` (every `χ ≠ 0`).
Gate (card R631): G1 attr-amount-of-energy law list L1 (the label of A3-M), Appendix A item 6;
G2 `variable_every_direction` gives it with one line (the gate's REWRITE: no new proof beyond it);
G3 GENERAL; G4 no place; G8 N = 1, S = W = T = 0.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R631, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 1 (WRITE); a new proof from its card (WRITE); the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 0dd4bf107e308d9d...). Class: CHECK-FREEZE-5: GENERAL (every direction, every κ ≥ 0, every χ ≠ 0). -/
theorem inertia_clause_every_direction {ι ι' : Type*} [Fintype ι] [Fintype ι'] {κ : ℝ}
    (hκ : 0 ≤ κ) (χ : ℝ) (E₀ S₀ : ι → ℝ) (E₀' S₀' : ι' → ℝ) (w : ι → E) (w' : ι' → E)
    (hw : ∀ i, κ * ‖w i‖ ^ 2 < 1) (hw' : ∀ j, κ * ‖w' j‖ ^ 2 < 1)
    (hE : ∑ i, E₀ i * gam κ ‖w i‖ = ∑ j, E₀' j * gam κ ‖w' j‖)
    (hP : ∑ i, (χ * (E₀ i * gam κ ‖w i‖)) • w i = ∑ j, (χ * (E₀' j * gam κ ‖w' j‖)) • w' j)
    (hχ : χ ≠ 0) (hoff : ∑ i, S₀ i = ∑ j, S₀' j) (V : E) (hV : κ * ‖V‖ ^ 2 < 1) :
    ∑ i, (E₀ i * gam κ ‖boostVel κ V (w i)‖ + S₀ i) =
        ∑ j, (E₀' j * gam κ ‖boostVel κ V (w' j)‖ + S₀' j) ∧
    ∑ i, (χ * (E₀ i * gam κ ‖boostVel κ V (w i)‖)) • boostVel κ V (w i) =
      ∑ j, (χ * (E₀' j * gam κ ‖boostVel κ V (w' j)‖)) • boostVel κ V (w' j) := by
  -- 1. call `variable_every_direction` (the statement's `χ`)
  obtain ⟨h1, h2⟩ := variable_every_direction hκ χ E₀ E₀' w w' hw hw' hE hP hχ V hV
  -- 3. momentum: its second conjunct
  refine ⟨?_, h2⟩
  -- 2. energy: `Finset.sum_add_distrib`, its first conjunct and `hoff`
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, hoff]

end Proofs.General.CircumstancesInertia

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.CircumstancesInertia.inertia_clause_every_direction
