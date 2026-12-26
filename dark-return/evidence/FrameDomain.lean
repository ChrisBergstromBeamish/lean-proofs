import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Util.TermReduce

/-!
Requires: project geometry G, admitted slice inside the causal boundary.
Already proved: verbatim dependencies of Premise.Geometry.InternalSpace
from trial1/premise_geometry/lean/GeometryPremise.lean (N1a, N9a, N9b).
Proves here: only the existing membership proofs for the two linked returns.
Exports: a fixed-time restriction of TheGeometry for every participant,
an arbitrary joint admitted subset and its participant event map.
Source SHA-256 b83eff69ca7ba074dcb6d03cf3bc858f721549a3a9cff58beafa10e89c1542f3
-/

namespace Premise.Geometry

noncomputable section

/-! ## The events: N1a, N1b, N4a, N4b -/

/-- N1a. The events E = ℝ × ℝ³: one real number of time and three of place. -/
abbrev Event : Type := ℝ × (Fin 3 → ℝ)

/-- Section 0. SU(2), the spin factor. -/
abbrev SU2 : Type := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- Section 0. SU(3), the colour factor. -/
abbrev SU3 : Type := ↥(Matrix.specialUnitaryGroup (Fin 3) ℂ)

/-- Section 0. U(1) = {u ∈ ℂ : |u| = 1}, the electric factor. -/
abbrev U1 : Type := Circle

/-- Section 0. G = SU(2) × SU(3) × U(1), in the site's order (spin, colour, electric). An element is g = (S, U, u);
products are taken factor by factor; the identity is e = (I₂, I₃, 1). -/
abbrev G : Type := SU2 × SU3 × U1

/-- Section 0. ζ = exp(2πi/3). -/
def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Section 0. ζ is a primitive cube root of 1. -/
theorem zeta_isPrimitiveRoot : IsPrimitiveRoot zeta 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rw [Nat.cast_ofNat] at h
  exact h

/-- Section 0. ζ³ = 1. -/
theorem zeta_pow_three : zeta ^ 3 = 1 := zeta_isPrimitiveRoot.pow_eq_one

/-- Section 0 and N9b. |ζ| = 1. -/
theorem norm_zeta : ‖zeta‖ = 1 := zeta_isPrimitiveRoot.norm'_eq_one (by norm_num)

/-- Section 0 and N9b. ζ as an element of U(1), since |ζ| = 1. -/
def zetaU1 : U1 := ⟨zeta, mem_sphere_zero_iff_norm.2 norm_zeta⟩

@[simp] theorem coe_zetaU1 : (zetaU1 : ℂ) = zeta := rfl

/-- Section 0. ζ³ = 1 in U(1). -/
theorem zetaU1_pow_three : zetaU1 ^ 3 = 1 := by
  apply Circle.ext
  rw [Circle.coe_pow, coe_zetaU1, Circle.coe_one]
  exact zeta_pow_three

/-- For u ∈ U(1): (star u) u = 1, that is |u|² = 1. -/
theorem star_mul_self_U1 (u : U1) : star (u : ℂ) * (u : ℂ) = 1 := by
  rw [← starRingEnd_apply, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

/-- A diagonal matrix whose diagonal entries lie in U(1) is unitary. -/
theorem diagonal_U1_mem_unitaryGroup {n : Type} [Fintype n] [DecidableEq n] (w : n → U1) :
    Matrix.diagonal (fun i => ((w i : U1) : ℂ)) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact star_mul_self_U1 (w i)

/-- N9b, for every u ∈ U(1): diag(u, u⁻¹) ∈ SU(2). -/
theorem spin_mem (u : U1) :
    Matrix.diagonal ![(u : ℂ), (u : ℂ)⁻¹] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    exacts [star_mul_self_U1 u, star_mul_self_U1 u⁻¹]
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp

/-- The cube roots of 1 in U(1). -/
def cubeRoots : Subgroup U1 where
  carrier := {u | u ^ 3 = 1}
  mul_mem' := by
    intro a b ha hb
    have ha' : a ^ 3 = 1 := ha
    have hb' : b ^ 3 = 1 := hb
    show (a * b) ^ 3 = 1
    rw [mul_pow, ha', hb', one_mul]
  one_mem' := by
    show (1 : U1) ^ 3 = 1
    exact one_pow 3
  inv_mem' := by
    intro a ha
    have ha' : a ^ 3 = 1 := ha
    show a⁻¹ ^ 3 = 1
    rw [inv_pow, ha', inv_one]

theorem mem_cubeRoots (u : U1) : u ∈ cubeRoots ↔ u ^ 3 = 1 := Iff.rfl

/-- ζ as a cube root of 1 in U(1). -/
def zeta3 : cubeRoots := ⟨zetaU1, (mem_cubeRoots _).2 zetaU1_pow_three⟩

/-- N9b, for every cube root u of 1 in U(1): u I₃ ∈ SU(3). -/
theorem colour_mem (w : cubeRoots) :
    ((w : U1) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hw : ((w : U1) : ℂ) ^ 3 = 1 := by
    have hw' : (w : U1) ^ 3 = 1 := (mem_cubeRoots _).1 w.2
    rw [← Circle.coe_pow, hw', Circle.coe_one]
  rw [Matrix.smul_one_eq_diagonal, Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨diagonal_U1_mem_unitaryGroup (fun _ => (w : U1)), ?_⟩
  simp only [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hw

/-- N9b. diag(ζ, ζ⁻¹) ∈ SU(2). -/
theorem N9b_spin : Matrix.diagonal ![zeta, zeta⁻¹] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  spin_mem zetaU1

/-- N9b. ζ I₃ ∈ SU(3). -/
theorem N9b_colour : zeta • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  colour_mem zeta3

/-- N9a, N9b. h₁ = (diag(ζ, ζ⁻¹), ζ I₃, 1) ∈ G. -/
def h₁ : G :=
  (⟨Matrix.diagonal ![zeta, zeta⁻¹], N9b_spin⟩, ⟨zeta • (1 : Matrix (Fin 3) (Fin 3) ℂ), N9b_colour⟩, 1)

/-- N9a, N9b. h₂ = (I₂, ζ I₃, ζ) ∈ G. -/
def h₂ : G := (1, ⟨zeta • (1 : Matrix (Fin 3) (Fin 3) ℂ), N9b_colour⟩, zetaU1)

def H : Subgroup G := Subgroup.closure {h₁, h₂}

abbrev InternalSpace : Type := G ⧸ H

end
end Premise.Geometry

namespace FrameDomain
open Premise.Geometry

/-- Bounded spatial extent. A symbolic region permits arbitrary boundary shape. -/
abbrev Region := {d : Set (Fin 3 → ℝ) // Bornology.IsBounded d}

/-- Every event is on the same time slice, inside the admitted region. -/
abbrev Slice (τ : ℝ) (D : Region) := {e : Event // e.1 = τ ∧ e.2 ∈ D.val}

/-- Each participant has its own point of the linked quotient. -/
abbrev Joint (ι : Type) (τ : ℝ) (D : Region) := ι → Slice τ D × InternalSpace

/-- The physical caller supplies the permitted joint configurations. -/
abbrev Allowed {ι : Type} {τ : ℝ} {D : Region} (S : Set (Joint ι τ D)) := {ω // ω ∈ S}

/-- No factorization. A region pulls back to every permitted internal argument
and every companion state consistent with this participant's event. -/
def place {ι : Type} {τ : ℝ} {D : Region} {S : Set (Joint ι τ D)}
    (i : ι) (ω : Allowed S) : Slice τ D := (ω.val i).1

end FrameDomain
