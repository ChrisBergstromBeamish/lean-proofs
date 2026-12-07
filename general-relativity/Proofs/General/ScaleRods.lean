import Mathlib
import Proofs.General.Scale
import Proofs.FieldEquations.CurvatureForm
import Proofs.Odds.CurvedOdds

/-!
# General/ScaleRods: the determinant of the joined rods, and their matrix in every orthonormal basis

Module `Proofs.General.ScaleRods`, beside `Proofs.General.Scale` (whose `joinedRods` it uses). Imports
Mathlib, `Proofs.General.Scale`, `Proofs.FieldEquations.CurvatureForm` (`heldMetric`) and
`Proofs.Odds.CurvedOdds` (`held_volume_factor`), the three files card R263 step 1 includes.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

* **`joinedRods_det`** (register row R263, WRITE, card `proof_cards\R263_joinedRods_det.md`): every
  dimension.
* **`joinedRods_heldMetric`** (register row R263, WRITE, the same card, step 6): three coordinates.
* The step `joinedRods_toMatrix` (card steps 2 and 3, every orthonormal basis; private until round 6,
  public since, below), and an `example` for the card's test case.

The statements are frozen in `plan\FROZEN.json` from `patterns_codex2\freeze_prep_5\FP5_Gemini.lean`;
there they stand in the namespace `Proofs.General.Scale`, which is opened here.

Round 6 (LEAN-WRITER-6G, 6 December 2026; `plan\ROUND6_WRITING_PLAN.md`, ROOT-G round 6, two PLACE
entries; CHECK-FREEZE-6 points 4 and 5): `joinedRods_toMatrix` is public where it stands (FROZEN row
index 386: GENERAL, every orthonormal basis of every finite index type), and `joinedRods_heldMetric`
is the text of FROZEN row index 387, which replaces row index 374: the same statement without
`(hn : ‖n‖ = 1)` and `(hΓ : Γ ≠ 0)`, so STRONGER, and the instance of `joinedRods_toMatrix` at `Fin 3`.
Both texts are frozen from `patterns_codex2\freeze_prep_6\FP6_Gemini.lean`. `joinedRods_det`'s
statement is unchanged.
-/

open Filter Topology

namespace Proofs.General.ScaleRods

open Proofs.General.Scale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A step of card R263 (steps 2 and 3, for every orthonormal basis): in an orthonormal basis `b`,
the matrix of the joined rods `L` is `1 + (Γ² − 1)·col(⟪bᵢ, n⟫)·row(⟪n, bⱼ⟫)`. Mathematics.

**The matrix of the joined rods in every orthonormal basis** (register row R263, card
`proof_cards\R263_joinedRods_det.md`, steps 2 and 3). For every real inner-product space `E`, every
orthonormal basis `b` of `E` over every finite index type `ι` (every number of distance coordinates),
every `n` (no unit condition), every `Γ` and every linear map `L` that is the joined rods
`ξ ↦ ξ + (Γ² − 1)⟪n, ξ⟫ n` (`joinedRods`, `Proofs.General.Scale`): the matrix of `L` in `b` is
`1 + (Γ² − 1)·col(⟪bᵢ, n⟫)·row(⟪n, bⱼ⟫)`.

Inputs (labelled): `b` an orthonormal basis over a finite `ι`; `n`; `Γ` (mathematics); `hL` (`L` is the
joined rods; `joinedRods` a DEFINITION). Anchor: mathematics. Class: GENERAL (CHECK-FREEZE-6: every
finite dimension, every basis). A member of the class: in every finite-dimensional `E`, the basis
`stdOrthonormalBasis ℝ E` with `joinedRods_det`'s own `L` (`id + (Γ² − 1)·(innerSL n).smulRight n`),
for every `n` and every `Γ`; `joinedRods_det`'s proof applies this theorem to it with every hypothesis
met. `joinedRods_heldMetric` is its instance at `Fin 3`.

Placement (LEAN-WRITER-6G, 6 December 2026): register row R263, `plan\ROUND6_WRITING_PLAN.md` ROOT-G
round 6 # 1 (PLACE): made public where it stands; the statement is the text frozen in
`plan\FROZEN.json` row index 386, byte for byte (`tools\freeze_hash.py` `sha256_full`
aa8a463b446b455f...); the proof is unchanged. Class: CHECK-FREEZE-6: GENERAL. -/
theorem joinedRods_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (n : E) (Γ : ℝ) (L : E →ₗ[ℝ] E)
    (hL : ∀ ξ, L ξ = joinedRods Γ n ξ) :
    LinearMap.toMatrix b.toBasis b.toBasis L =
      1 + Matrix.replicateCol (Fin 1) (fun i => (Γ ^ 2 - 1) * inner ℝ (b i) n) *
        Matrix.replicateRow (Fin 1) (fun j => inner ℝ n (b j)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, hL, joinedRods, inner_add_right, inner_smul_right,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Matrix.one_apply, orthonormal_iff_ite.mp b.orthonormal i j]
  ring

/-- **The joined rods have determinant `Γ²`** (card R263). For every finite-dimensional real
inner-product space `E` (every number of distance coordinates), every unit direction `n` and every
`Γ`: the joined rods `ξ ↦ ξ + (Γ² − 1)⟪n, ξ⟫ n` (`joinedRods`, `Proofs.General.Scale`) are a linear
map `L` with `det L = Γ²`, so `√(det L) = |Γ|`.

Inputs (card R263, labelled): `E` finite-dimensional (every dimension); `n` with `|n| = 1`; `Γ`
(mathematics; `joinedRods` a DEFINITION). Anchor: mathematics. Class: GENERAL (CHECK-FREEZE-5: every
dimension of `E`).

Pseudo code (card `proof_cards\R263_joinedRods_det.md`, word for word; one card for both statements):
  1. include Proofs/General/Scale.lean (joinedRods :660, joined_rods_from_bridge :716), Proofs/FieldEquations/CurvatureForm.lean (heldMetric :416), Proofs/Odds/CurvedOdds.lean (held_volume_factor :139)
  2. write joinedRods Gamma n as id + (Gamma^2 - 1) . (innerSL n).smulRight n (a linear map)
  3. call LinearMap.det_toMatrix (LinearAlgebra/Determinant.lean:203) with stdOrthonormalBasis (Analysis/InnerProductSpace/PiL2.lean:1058): the matrix is 1 + (Gamma^2 - 1) col(n) row(n)
  4. call Matrix.det_one_add_replicateCol_mul_replicateRow (LinearAlgebra/Matrix/SchurComplement.lean:416): det = 1 + (Gamma^2 - 1) |n|^2 = Gamma^2
  5. call Real.sqrt_sq_eq_abs (Analysis/Real/Sqrt.lean:188): sqrt det = |Gamma|
  6. three coordinates: unfold heldMetric; 1/(1/Gamma^2) - 1 = Gamma^2 - 1 (rw [one_div_one_div]): held_volume_factor is the instance
  7. local_factor_is_inverse_clock: call joined_rods_from_bridge's last conjunct (fallerH = joinedRods (f_P/f) n), then this lemma at Gamma = f_P/f > 0: the local factor is f_P/f (1/f in A's units)

This proof follows steps 1 to 5 (step 3's matrix, `1 + (Γ² − 1)·col·row` in the basis
`stdOrthonormalBasis`, is the step `joinedRods_toMatrix` above (public since round 6, FROZEN row index
386), written for every orthonormal basis; step 4 uses Parseval, `OrthonormalBasis.sum_inner_mul_inner`,
for `Σᵢ ⟪n, bᵢ⟫⟪bᵢ, n⟫ = |n|²`). Step 6's line reads `rw [one_div_one_div]` since round 6 (card R263's
change of round 6; it read `field_simp` before).
Step 6 is `joinedRods_heldMetric`. Step 7 is the statement `local_factor_is_inverse_clock`, which is
no row of this part (no row of `plan\FROZEN.json` bears that name): not written here.
Gate (card R263): GO (LIKELY); G1 force-gravity-overlap C2, 2.3; force-electrostatic-overlap route (a);
force-strong-overlap 3.6 R1; G3 GENERAL; G4 no place; G8 N = 1, S = W = T = 0.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R263, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 4 (WRITE); a new proof from its card (WRITE); the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` d2fe9a9d3129cf10...). Class: CHECK-FREEZE-5: GENERAL (every dimension of E). -/
theorem joinedRods_det [FiniteDimensional ℝ E] (n : E) (hn : ‖n‖ = 1) (Γ : ℝ) :
    ∃ L : E →ₗ[ℝ] E, (∀ ξ, L ξ = joinedRods Γ n ξ) ∧ LinearMap.det L = Γ ^ 2 ∧
      Real.sqrt (LinearMap.det L) = |Γ| := by
  -- 2. the joined rods as a linear map: `id + (Γ² − 1) • (innerSL n).smulRight n`
  set L : E →ₗ[ℝ] E := LinearMap.id +
    (Γ ^ 2 - 1) • ((innerSL ℝ n).smulRight n : E →L[ℝ] E).toLinearMap with hLdef
  have hL : ∀ ξ, L ξ = joinedRods Γ n ξ := by
    intro ξ
    simp only [hLdef, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_smul, joinedRods]
  -- 3. `LinearMap.det_toMatrix` with `stdOrthonormalBasis`: the matrix is `1 + (Γ² − 1) col row`
  set b := stdOrthonormalBasis ℝ E
  have hdet : LinearMap.det L = Γ ^ 2 := by
    rw [← LinearMap.det_toMatrix b.toBasis, joinedRods_toMatrix b n Γ L hL]
    -- 4. `Matrix.det_one_add_replicateCol_mul_replicateRow`
    refine (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) _ _).trans ?_
    have hpars : ∑ i, inner ℝ n (b i) * inner ℝ (b i) n = ‖n‖ ^ 2 := by
      rw [b.sum_inner_mul_inner n n, real_inner_self_eq_norm_sq]
    simp only [dotProduct]
    have e : ∑ i, inner ℝ n (b i) * ((Γ ^ 2 - 1) * inner ℝ (b i) n) =
        (Γ ^ 2 - 1) * ∑ i, inner ℝ n (b i) * inner ℝ (b i) n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hpars, hn]
    ring
  -- 5. `Real.sqrt_sq_eq_abs`
  exact ⟨L, hL, hdet, by rw [hdet, Real.sqrt_sq_eq_abs]⟩

/-- Instance of `joinedRods_toMatrix` (`Proofs/General/ScaleRods.lean`), at `ι = Fin 3`, with
`heldMetric` unfolded. It discharges `ι := Fin 3` with its `Fintype` and `DecidableEq`; every other
hypothesis (`b`, `n`, `Γ`, `hL`) it passes on as its own.

**The joined rods in three coordinates: the matrix is `heldMetric (1/Γ²) n`** (card R263, step 6).
For every real inner-product space `E` with an orthonormal basis `b` of three vectors (one time
coordinate and three distance coordinates: the allowed specific case, PROOF_GATE G3), every `n` and
every `Γ` (no unit condition on `n` and no condition on `Γ`, since round 6) and every linear map `L`
that is the joined rods: the matrix of `L` in `b` is `heldMetric (1/Γ²) n`
(`Proofs.FieldEquations.heldMetric`, CS-P15), with `n` read in `b`. At `Γ = 0` only the right side
divides: Lean's `1/0 = 0` makes `1/Γ²` and `1/(1/Γ²)` both `0`, so its coefficient `1/(1/Γ²) − 1`
is `−1 = Γ² − 1`, the left side's coefficient (the matrix of the joined rods has no division);
CHECK-FREEZE-6 point 4: a convention point, with no reading of `1/Γ²` there. With
`joinedRods_det` (every dimension), `held_volume_factor` (`Proofs.Odds.CurvedOdds`) is the instance
`Fv = 1/Γ²` of `√det = |Γ|`: `1/√(1/Γ²) = |Γ|` (the `example` below, where `|n| = 1` and `Γ ≠ 0` are
the hypotheses of `joinedRods_det` and `held_volume_factor`).

Inputs (card R263, labelled): `b` an orthonormal basis of three vectors; `n`; `Γ`; `hL` (`L` is the
joined rods). Anchor: mathematics. Class: GENERAL in its allowed case (CHECK-FREEZE-5; CHECK-FREEZE-6:
GENERAL in its allowed case, instance of `joinedRods_toMatrix`).

Pseudo code (card `proof_cards\R263_joinedRods_det.md`, word for word; one card for both statements):
  1. include Proofs/General/Scale.lean (joinedRods :660, joined_rods_from_bridge :716), Proofs/FieldEquations/CurvatureForm.lean (heldMetric :416), Proofs/Odds/CurvedOdds.lean (held_volume_factor :139)
  2. write joinedRods Gamma n as id + (Gamma^2 - 1) . (innerSL n).smulRight n (a linear map)
  3. call LinearMap.det_toMatrix (LinearAlgebra/Determinant.lean:203) with stdOrthonormalBasis (Analysis/InnerProductSpace/PiL2.lean:1058): the matrix is 1 + (Gamma^2 - 1) col(n) row(n)
  4. call Matrix.det_one_add_replicateCol_mul_replicateRow (LinearAlgebra/Matrix/SchurComplement.lean:416): det = 1 + (Gamma^2 - 1) |n|^2 = Gamma^2
  5. call Real.sqrt_sq_eq_abs (Analysis/Real/Sqrt.lean:188): sqrt det = |Gamma|
  6. three coordinates: unfold heldMetric; 1/(1/Gamma^2) - 1 = Gamma^2 - 1 (rw [one_div_one_div]): held_volume_factor is the instance
  7. local_factor_is_inverse_clock: call joined_rods_from_bridge's last conjunct (fallerH = joinedRods (f_P/f) n), then this lemma at Gamma = f_P/f > 0: the local factor is f_P/f (1/f in A's units)

This proof follows step 6 (on the matrix of step 3, `joinedRods_toMatrix`): unfold `heldMetric`, and
`1/(1/Γ²) − 1 = Γ² − 1` (`rw [one_div_one_div]`, which holds for every real `Γ`; it was `field_simp`
before round 6). The plan lists `joinedRods_det` as called; the matrix does not
follow from the determinant, so this proof calls the shared step `joinedRods_toMatrix` instead, and
the `example` after it joins the two with `held_volume_factor`.
Gate (card R263): as `joinedRods_det`; G8 N = 1 (the allowed specific case).

Placement (LEAN-WRITER-5G, 6 December 2026): register row R263, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 5 (WRITE); a new proof from its card (WRITE); the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 0caaa180bf1e77f2...). Class: CHECK-FREEZE-5: GENERAL in its allowed case.

Placement, round 6 (LEAN-WRITER-6G, 6 December 2026): `plan\ROUND6_WRITING_PLAN.md` ROOT-G round 6 # 2 (PLACE: replace the placed text): the statement is the text frozen in `plan\FROZEN.json` row index 387, byte for byte (`tools\freeze_hash.py` `sha256_full` 5dcec17863790b81...), which replaces row index 374 (`0caaa180...`, kept there as the record, state `replaced`); `(hn : ‖n‖ = 1)` and `(hΓ : Γ ≠ 0)` are dropped (REV-LEAN-5G N1: neither was used), so the statement is STRONGER and row index 374's text follows from it. Class: CHECK-FREEZE-6: GENERAL in its allowed case (`Fin 3`); instance of `joinedRods_toMatrix`. -/
theorem joinedRods_heldMetric (b : OrthonormalBasis (Fin 3) ℝ E) (n : E)
    (Γ : ℝ) (L : E →ₗ[ℝ] E) (hL : ∀ ξ, L ξ = joinedRods Γ n ξ) :
    LinearMap.toMatrix b.toBasis b.toBasis L =
      Proofs.FieldEquations.heldMetric (1 / Γ ^ 2) (fun i => inner ℝ (b i) n) := by
  -- step 3's matrix, then 6. unfold `heldMetric`; `1/(1/Γ²) − 1 = Γ² − 1`
  rw [joinedRods_toMatrix b n Γ L hL]
  unfold Proofs.FieldEquations.heldMetric
  have hk : 1 / (1 / Γ ^ 2) - 1 = Γ ^ 2 - 1 := by rw [one_div_one_div]
  rw [hk]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.replicateCol_apply, Matrix.replicateRow_apply, smul_eq_mul,
    real_inner_comm n (b j)]
  ring

/-- Card R263's test case ("three coordinates return held_volume_factor"; not load bearing): with
three coordinates, `joinedRods_det` and `joinedRods_heldMetric` give `√det (heldMetric (1/Γ²) n) = |Γ|`,
and `held_volume_factor` at `Fv = 1/Γ²` gives the same number, `1/√(1/Γ²)`. -/
example (b : OrthonormalBasis (Fin 3) ℝ E) (n : E) (hn : ‖n‖ = 1) (Γ : ℝ) (hΓ : Γ ≠ 0) :
    Real.sqrt (Proofs.FieldEquations.heldMetric (1 / Γ ^ 2) (fun i => inner ℝ (b i) n)).det = |Γ| ∧
      Real.sqrt (Proofs.FieldEquations.heldMetric (1 / Γ ^ 2) (fun i => inner ℝ (b i) n)).det =
        1 / Real.sqrt (1 / Γ ^ 2) := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b.toBasis
  obtain ⟨L, hL, hdet, hsq⟩ := joinedRods_det n hn Γ
  have hM := joinedRods_heldMetric b n Γ L hL
  have hdetM : (Proofs.FieldEquations.heldMetric (1 / Γ ^ 2) (fun i => inner ℝ (b i) n)).det =
      LinearMap.det L := by
    rw [← hM, LinearMap.det_toMatrix]
  have hsum : ∑ j, (fun i => inner ℝ (b i) n) j ^ 2 = 1 := by
    have h := b.sum_inner_mul_inner n n
    rw [real_inner_self_eq_norm_sq, hn, one_pow] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by simp only [real_inner_comm n (b j)]; ring
  refine ⟨by rw [hdetM, hsq], ?_⟩
  exact Proofs.Odds.held_volume_factor (1 / Γ ^ 2) _ (by positivity) hsum

end Proofs.General.ScaleRods

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.ScaleRods.joinedRods_toMatrix
#print axioms Proofs.General.ScaleRods.joinedRods_det
#print axioms Proofs.General.ScaleRods.joinedRods_heldMetric
