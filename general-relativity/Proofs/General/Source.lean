import Mathlib

/-!
# L6.2-a · General/Source: the complete amount, each entry added in once, for any division

Module `Proofs.General.Source` (LEAN-6A, Document 6, item L6.2-a of the audit AUDIT-6-A, section
2.2, 3 December 2026). Imports Mathlib only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026): "Every lean proof must prove that it is general." On the class:
"Basically, it's an arbitrary distribution of mass and energy."

## The claim it carries (L6.2-a)

`complete_amount`. For any finite set `s` of entries of any type (the rest energy of each body,
the energy of motion of each, every potential energy of every grouping of bodies, every form of
energy), each entry `e` with its energy `E e` in A's units (any real number: a potential energy may
be negative), and any division into pieces `t` of any type, with any real shares `σ e j` of each
entry among the pieces that add up to one for every entry (each entry added in once):

* the amounts of the pieces, `𝓜_j = (1/C²) Σₑ σ e j · E e`, add up to the complete amount
  `𝓜 = (1/C²) Σₑ E e`;
* so the total does not depend on the division: any two divisions give the same total;
* the assignment of each entry to exactly one piece is the instance with shares `1` and `0` (the
  form of `Finset.sum_fiberwise`).

## The class it covers

Every finite set of entries, every value of every entry, every division into any finite set of
pieces, every real sharing of each entry among the pieces (an entry that is not divided is the
instance with one share equal to `1`), and every `C`. No body, number of bodies, place, region or
form of energy is named. The pieces are any parts: for the documents, the insides of closed
surfaces that divide a region.

## Premises, with their labels

* `completeAmount`, `pieceAmount`: DEFINITION (axiom A3, item 1: the complete amount, every form of
  energy entered in A's units, `𝓜 = E/C²`).
* `hσ`, `hσ'`: each entry added in once (its shares add up to one): DEFINITION (axiom A3, item 1:
  every entry once).
* Mathlib (mathematics): finite sums.

General relativity: no statement of it is a premise, and none is used.

## What this module does not show

* The value of each entry: in particular the exact amount of a potential energy of a grouping of
  bodies, as a function of their amounts and places, past what the premises on file fix (AUDIT-6-A,
  6.2-A; not yet understood).
* Where the rest-energy equivalent of a potential energy sits: not yet understood (the author,
  msg_1214). The statement holds for every sharing, so it places no entry.
* Conservation in time and through closed surfaces (6.2-C) and the law each observer writes
  (6.2-D).
-/

namespace Proofs.General.Source

/-- The complete amount of the finite set of entries `s`, each entry `e` with its energy `E e` in
A's units: `𝓜 = (1/C²) Σₑ E e`. A definition (axiom A3, item 1). -/
noncomputable def completeAmount {ι : Type*} (C : ℝ) (s : Finset ι) (E : ι → ℝ) : ℝ :=
  (∑ e ∈ s, E e) / C ^ 2

/-- The amount of the piece `j` of a division in which the entry `e` has the share `σ e j`:
`𝓜_j = (1/C²) Σₑ σ e j · E e`. A definition. -/
noncomputable def pieceAmount {ι κ : Type*} (C : ℝ) (s : Finset ι) (E : ι → ℝ) (σ : ι → κ → ℝ)
    (j : κ) : ℝ :=
  (∑ e ∈ s, σ e j * E e) / C ^ 2

/-- A step of L6.2-a: with shares that add up to one for every entry, the amounts of the pieces
add up to the complete amount. -/
theorem pieces_add_up {ι κ : Type*} (C : ℝ) (s : Finset ι) (E : ι → ℝ) (t : Finset κ)
    (σ : ι → κ → ℝ) (hσ : ∀ e ∈ s, ∑ j ∈ t, σ e j = 1) :
    ∑ j ∈ t, pieceAmount C s E σ j = completeAmount C s E := by
  unfold pieceAmount completeAmount
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_mul, hσ e he, one_mul]

/-- **L6.2-a. The complete amount: any finite set of entries of every form, any division into
pieces, each entry added in once; the total does not depend on the division.**

For every finite set `s` of entries of any type, every value `E e` of each entry in A's units,
every `C`, every finite set `t` of pieces of any type, and every two sharings `σ`, `σ'` of the
entries among the pieces whose shares add up to one for every entry (`hσ`, `hσ'`: each entry added
in once, DEFINITION, axiom A3 item 1):

* `Σⱼ 𝓜_j = 𝓜`: the amounts of the pieces add up to the complete amount;
* `Σⱼ 𝓜_j(σ) = Σⱼ 𝓜_j(σ')`: the total does not depend on the division;
* for every assignment `π` of each entry to one piece of `t`, the amounts of the pieces add up to
  the complete amount (the instance with shares `1` and `0`).

Class: every finite set of entries of every form and value, every division, every sharing. -/
theorem complete_amount {ι κ : Type*} [DecidableEq κ] (C : ℝ) (s : Finset ι) (E : ι → ℝ) (t : Finset κ)
    (σ σ' : ι → κ → ℝ) (hσ : ∀ e ∈ s, ∑ j ∈ t, σ e j = 1)
    (hσ' : ∀ e ∈ s, ∑ j ∈ t, σ' e j = 1) :
    ∑ j ∈ t, pieceAmount C s E σ j = completeAmount C s E ∧
      ∑ j ∈ t, pieceAmount C s E σ j = ∑ j ∈ t, pieceAmount C s E σ' j ∧
      ∀ π : ι → κ, (∀ e ∈ s, π e ∈ t) →
        ∑ j ∈ t, pieceAmount C s E (fun e j => if π e = j then 1 else 0) j =
          completeAmount C s E := by
  refine ⟨pieces_add_up C s E t σ hσ,
    (pieces_add_up C s E t σ hσ).trans (pieces_add_up C s E t σ' hσ').symm, fun π hπ => ?_⟩
  apply pieces_add_up
  intro e he
  rw [Finset.sum_ite_eq]
  simp [hπ e he]

end Proofs.General.Source

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.Source.pieces_add_up
#print axioms Proofs.General.Source.complete_amount
