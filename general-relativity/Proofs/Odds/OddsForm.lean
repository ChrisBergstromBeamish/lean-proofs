import Proofs.Odds.CurvedOdds

/-!
# ODDS-JOIN mirror: the forms of `Proofs.Odds.CurvedOdds`, stated by `rfl`

Task ODDS-JOIN, 2 December 2026 (written by a Claude agent; no Codex). The module
`CollapseFromObservation.OddsJoin` (file `OddsJoin.lean` of the project
`collapse-from-observation`,
another Lean project) copies these three forms as
`volumeOdds`, `UniformPhysVolSampling` and `PhysVolOfOption`. Each line below shows, under the
kernel of this project, that the definitions here have exactly the copied formula.
-/

namespace Proofs.Odds
variable {ι : Type*} [Fintype ι]
theorem odds_form (p w : ι → ℝ) (i : ι) : odds p w i = p i * w i / ∑ j, p j * w j := rfl
theorem sampling_form (P vol : ι → ℝ) :
    UniformPhysVolSampling P vol ↔ ∀ i, P i = vol i / ∑ j, vol j := Iff.rfl
theorem physVol_form (V : ℝ) (p w vol : ι → ℝ) :
    PhysVolOfOption V p w vol ↔ ∀ i, vol i = V * p i * w i := Iff.rfl
end Proofs.Odds
