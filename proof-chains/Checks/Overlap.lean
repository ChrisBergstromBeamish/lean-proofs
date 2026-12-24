import Init

/-!
Anchor contract for a normalization regression check (mathematics only)

Observed anchor (trial1/premise2/premise.json, P2, and
trial1/premise_collapse/premise.json, A5): Bach, Pope, Liou and Batelaan,
New J. Phys. 15, 033018 (2013), arXiv:1210.6243v1. Single registered
electron positions accumulate into a pattern (P2 and A5). The pattern
depends on which slits are open (P2).

Fix one slit setting and its pattern. Use the relative frequencies of the
registered positions as weights. Keep the permitted options, the assignment
of states and the selected measurable coordinate fixed. Only the common
positive scale changes. This check neither derives the pattern nor compares
different slit settings. No data or calibration constants are fitted.

G (Geometry): GeometryPremise.lean (Event, InternalSpace, TheGeometry)
supplies the shape of a full state. In the project instance R is real,
Spin = SU(2), Colour = SU(3), Charge = U(1), and cosets identifies g with
g h for h in H. This keeps t, x, y, z and all 3 + 8 + 1 internal directions
together. No global coordinates on the quotient or split of a wave are used.

Gr (Granularity): the list of permitted options is supplied and held fixed.
C (Collapse): the observable is read at each registered position. The
normalized mean uses the weighting convention of CollapsePremise.lean
Places.centre. N6c gives the finite real normalization criterion. Here
only its common factor direction is needed. The scalar step works over
any ordered field in Init. No physical law or experimental result is
assumed in either proof.
-/
namespace Overlap

open Lean.Grind

variable {R Spin Colour Charge ι V : Type}

/-- Rests on GeometryPremise.lean N3a, N7 and N9a, with the coset relation supplied. -/
abbrev State16 (R : Type) (cosets : Setoid (Spin × Colour × Charge)) :=
  (R × (Fin 3 → R)) × Quotient cosets

variable [Field R]
variable {cosets : Setoid (Spin × Colour × Charge)}

/-- Rests on the denominator in CollapsePremise.lean N6c. -/
def total (options : List ι) (weight : ι → R) : R :=
  (options.map weight).sum

/-- Rests on the normalized weighted mean in CollapsePremise.lean Places.centre.
    The observation may depend jointly on the entire state. -/
def centre [Zero V] [Add V] [SMul R V] (options : List ι)
    (state : ι → State16 R cosets) (observe : State16 R cosets → V)
    (weight : ι → R) : V :=
  (options.map fun i => (weight i / total options weight) • observe (state i)).sum

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- Cancellation for any numerator, including a zero weight. -/
theorem commonFactor_odds (z c : R) (hz : 0 < z) (hc : 0 < c) :
    0 < c * z ∧ ∀ a : R, (c * a) / (c * z) = a / z := by
  refine ⟨OrderedRing.mul_pos hc hz, ?_⟩
  intro a
  have hc0 : c ≠ 0 := (Std.ne_of_lt hc).symm
  rw [Field.div_eq_mul_inv, Field.inv_mul, Field.div_eq_mul_inv,
      CommSemiring.mul_comm c a, ← Semiring.mul_assoc, Semiring.mul_assoc a c,
      Field.mul_inv_cancel hc0, Semiring.mul_one]

/-- DERIVE-LOCAL-FACTOR.md §5 LF-1(1), common factor case.
    The same options, states and observation occur on both sides.
    Nonnegativity restricts the inputs to weights. The cancellation also
    works for signed inputs with positive total. No force is inferred. -/
theorem commonFactor_centre [Zero V] [Add V] [SMul R V] (options : List ι)
    (state : ι → State16 R cosets) (observe : State16 R cosets → V)
    (weight : ι → R) (c : R) (_hw : ∀ i ∈ options, 0 ≤ weight i)
    (hz : 0 < total options weight) (hc : 0 < c) :
    0 < total options (fun i => c * weight i) ∧
    centre options state observe (fun i => c * weight i) =
      centre options state observe weight := by
  have scale : ∀ xs : List ι, total xs (fun i => c * weight i) = c * total xs weight := by
    intro xs
    unfold total
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, Semiring.mul_zero]
    | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih, Semiring.left_distrib]
  obtain ⟨positive, cancel⟩ := commonFactor_odds (total options weight) c hz hc
  unfold centre
  rw [scale options]
  exact ⟨positive, congrArg List.sum (List.map_congr_left fun i _ =>
    congrArg (fun p : R => p • observe (state i)) (cancel (weight i)))⟩

end Overlap
