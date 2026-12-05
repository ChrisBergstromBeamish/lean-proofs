import Mathlib

/-!
# L6.2-a · General/Source: the complete amount, each entry added in once, for any division

Module `Proofs.General.Source` (LEAN-6A, Document 6, item L6.2-a of the audit AUDIT-6-A, section
2.2, 3 December 2026; the form for an arbitrary distribution added by LEAN-6C on 3 December 2026,
the review REV-9's R9-16). Imports Mathlib only.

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

`complete_amount_measure` (REV-9, R9-16), the same claim for an arbitrary distribution: for every
signed measure `E` on any measurable space of entries (point amounts, densities, every potential
energy, and mixtures of them; negative values allowed) and every countable division of the entries
into measurable pieces that do not overlap and cover them, the amounts of the pieces `E(Aᵢ)/C²` add
up to the complete amount `E(everything)/C²`; so any two such divisions give the same total.

## The class it covers

Every finite set of entries, every value of every entry, every division into any finite set of
pieces, every real sharing of each entry among the pieces (an entry that is not divided is the
instance with one share equal to `1`), and every `C`. No body, number of bodies, place, region or
form of energy is named. The pieces are any parts: for the documents, the insides of closed
surfaces that divide a region.

`complete_amount_measure`: every measurable space of entries (it need not be the space of places),
every signed measure on it, every countable division into measurable pieces, and every `C`. A
distribution with a continuum of entries is in this class; the finite form `complete_amount` with
every entry in a piece of its own is the case of entries with point weights, and it stays.

## LAW-1: the law each observer writes (LEAN-6D, 3 December 2026)

`law_from_point_amount` (stubs.json "source": "the law of gravity each observer writes";
`GR-Dec 3\doc6\derive\LAW_DERIVATION.md`, Steps 1 to 6 and section 8). From the author's hint that
the curvature total of a region is a function of the complete amount inside it, one function for
every arrangement and every bounded region (H-P, HINT), with additivity over every division
(mathematics; A3 item 1), the bound of that function near zero (DERIVED from the class, CHECK-DERIV
L-1) and the observation at infinite distance (D12, OBSERVED): the
curvature total of every region is `G` times the complete amount inside it, with one constant `G`;
the same `G` in the units of every observer on a platform; and only the first power of the clock
rate keeps `G` the same for every observer. Its class: every type of regions, every division, every
curvature total and every complete amount that add over it; no space, body, centre, number of
bodies, chosen clock or power is in a hypothesis. Its step `additive_near_zero_linear` is Cauchy's
(a function additive near zero and bounded there is linear there).

## Premises, with their labels

* `completeAmount`, `pieceAmount`: DEFINITION (axiom A3, item 1: the complete amount, every form of
  energy entered in A's units, `𝓜 = E/C²`).
* `hσ`, `hσ'`: each entry added in once (its shares add up to one): DEFINITION (axiom A3, item 1:
  every entry once).
* For `complete_amount_measure`: the complete amount of a continuum of entries is a signed measure
  `E` (every part added in once: DEFINITION, axiom A3 item 1 for a continuum); the pieces are
  measurable, do not overlap and cover the entries (`hA`, `hd`, `hU`): the division, mathematics.
* Mathlib (mathematics): finite sums; countable additivity of a signed measure
  (`hasSum_of_disjoint_iUnion`).

General relativity: no statement of it is a premise, and none is used.

## What this module does not show

* The value of each entry: in particular the exact amount of a potential energy of a grouping of
  bodies, as a function of their amounts and places, past what the premises on file fix (AUDIT-6-A,
  6.2-A; not yet understood).
* Where the rest-energy equivalent of a potential energy sits: not yet understood (the author,
  msg_1214). The statement holds for every sharing, so it places no entry.
* Conservation in time and through closed surfaces (6.2-C) and the law each observer writes
  (6.2-D). (LEAN-6D: the law each observer writes is `law_from_point_amount` below, derived from
  the hint H-P; H-P itself is the author's hint and is not derived in this module. The condition
  on the curvature that is equivalent to conservation through closed surfaces is
  `conserved_iff_clock_curvature_totals`, `Proofs\General\FieldEquations.lean`.)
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

open MeasureTheory in
/-- **L6.2-a for an arbitrary distribution (REV-9, R9-16). The complete amount as a signed
measure: every countable division into pieces, each part added in once; the total does not depend
on the division.**

For every measurable space `α` of entries (any type; it need not be the space of places), every
signed measure `E` on it (its values are finite numbers, as Mathlib's signed measures are; the
complete amount of the entries in A's units of energy: point amounts,
densities, every potential energy and mixtures of them, negative values allowed; DEFINITION, axiom
A3 item 1 for a continuum: every part added in once), every `C`, and every countable division `A`
of the entries into measurable pieces that do not overlap and cover them (`hA`, `hd`, `hU`:
mathematics):

* the amounts of the pieces, `E(Aᵢ)/C²`, add up to the complete amount `E(everything)/C²`;
* for every other countable division `B` of the same kind, the totals are the same:
  `Σᵢ E(Aᵢ)/C² = Σⱼ E(Bⱼ)/C²`.

It places nothing: no entry is given a place, and the division is any division. Class: every
distribution of energy given as a signed measure, every countable division, every `C`; no body,
number of bodies, place, region or form of energy is named. -/
theorem complete_amount_measure {α : Type*} [MeasurableSpace α] (C : ℝ) (E : SignedMeasure α)
    {ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hU : ⋃ i, A i = Set.univ) :
    HasSum (fun i => E (A i) / C ^ 2) (E Set.univ / C ^ 2) ∧
      ∀ {κ : Type*} [Countable κ] (B : κ → Set α), (∀ j, MeasurableSet (B j)) →
        Pairwise (Function.onFun Disjoint B) → ⋃ j, B j = Set.univ →
        ∑' i, E (A i) / C ^ 2 = ∑' j, E (B j) / C ^ 2 := by
  have hAsum : HasSum (fun i => E (A i) / C ^ 2) (E Set.univ / C ^ 2) := by
    have h := E.hasSum_of_disjoint_iUnion hA hd
    rw [hU] at h
    exact h.div_const _
  refine ⟨hAsum, fun B hB hdB hUB => ?_⟩
  have hBsum : HasSum (fun j => E (B j) / C ^ 2) (E Set.univ / C ^ 2) := by
    have h := E.hasSum_of_disjoint_iUnion hB hdB
    rw [hUB] at h
    exact h.div_const _
  exact hAsum.tsum_eq.trans hBsum.tsum_eq.symm

/-! ## LAW-1. The law each observer writes, from the point-amount hint (LEAN-6D) -/

open Filter Topology

/-- A step of LAW-1 (Cauchy's functional equation, in a local form; mathematics). For every
function `ψ` of the reals and every `ε > 0`: if `ψ (a + b) = ψ a + ψ b` for all `a, b` in `[0, ε)`
and `ψ` is bounded on `[0, ε)`, then there is a constant `c` with `ψ x = c · x` for every `x` in
`[0, ε)`. The constant is `ψ(ε/2)/(ε/2)`; the proof writes each `x` as a whole multiple of
`(ε/2)/(n + 1)` plus a remainder below `(ε/2)/(n + 1)`; additivity and the bound give the remainder's
share at most `(B + |c|·ε/2)/(n + 1)`, which goes to zero (the whole multiples are used only inside
this transitive argument, and the argument needs them). Continuity is not assumed. -/
theorem additive_near_zero_linear (ψ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hadd : ∀ a b, 0 ≤ a → a < ε → 0 ≤ b → b < ε → ψ (a + b) = ψ a + ψ b)
    (hbd : ∃ B, ∀ x, 0 ≤ x → x < ε → |ψ x| ≤ B) :
    ∃ c : ℝ, ∀ x, 0 ≤ x → x < ε → ψ x = c * x := by
  obtain ⟨B, hB⟩ := hbd
  set x₀ := ε / 2 with hx₀
  have hx₀pos : 0 < x₀ := by positivity
  have hx₀lt : x₀ < ε := by linarith
  refine ⟨ψ x₀ / x₀, ?_⟩
  set c := ψ x₀ / x₀ with hc_def
  have h0 : ψ 0 = 0 := by
    have := hadd 0 0 le_rfl hε le_rfl hε
    rw [add_zero] at this
    linarith
  have hmul : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → (k : ℝ) * y < ε → ψ (k * y) = k * ψ y := by
    intro k
    induction k with
    | zero => intro y _ _; simp [h0]
    | succ n ih =>
      intro y hy hlt
      push_cast at hlt ⊢
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hny : (n : ℝ) * y < ε := by nlinarith
      have hy' : y < ε := by nlinarith
      have hny0 : 0 ≤ (n : ℝ) * y := mul_nonneg hn hy
      rw [add_mul, one_mul, hadd _ _ hny0 hny hy hy', ih y hy hny]
      ring
  intro x hx0 hxε
  -- the remainders
  let δ : ℕ → ℝ := fun n => x₀ / ((n : ℝ) + 1)
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  let m : ℕ → ℕ := fun n => ⌊x / δ n⌋₊
  let r : ℕ → ℝ := fun n => x - (m n : ℝ) * δ n
  have hmδ : ∀ n, (m n : ℝ) * δ n ≤ x := fun n => by
    have := Nat.floor_le (div_nonneg hx0 (hδpos n).le) (a := x / δ n)
    calc (m n : ℝ) * δ n ≤ x / δ n * δ n := by
          exact mul_le_mul_of_nonneg_right this (hδpos n).le
      _ = x := by field_simp [(hδpos n).ne']
  have hrlt : ∀ n, r n < δ n := fun n => by
    have h1 := Nat.lt_floor_add_one (x / δ n)
    have h2 : x < ((m n : ℝ) + 1) * δ n := by
      calc x = x / δ n * δ n := by field_simp [(hδpos n).ne']
        _ < ((m n : ℝ) + 1) * δ n := mul_lt_mul_of_pos_right h1 (hδpos n)
    change x - (m n : ℝ) * δ n < δ n
    linarith
  have hr0 : ∀ n, 0 ≤ r n := fun n => by
    change 0 ≤ x - (m n : ℝ) * δ n
    linarith [hmδ n]
  have hδle : ∀ n, δ n ≤ x₀ := fun n => by
    change x₀ / ((n : ℝ) + 1) ≤ x₀
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  -- the step: ψ x − c x = ψ (r n) − c (r n) for every n
  have hstep : ∀ n, ψ x - c * x = ψ (r n) - c * r n := by
    intro n
    have hN : ((n : ℝ) + 1) * δ n = x₀ := by
      change ((n : ℝ) + 1) * (x₀ / ((n : ℝ) + 1)) = x₀
      field_simp
    have hδψ : ψ x₀ = ((n : ℝ) + 1) * ψ (δ n) := by
      have := hmul (n + 1) (δ n) (hδpos n).le (by push_cast; rw [hN]; exact hx₀lt)
      push_cast at this
      rw [← this, hN]
    have hmψ : ψ ((m n : ℝ) * δ n) = (m n : ℝ) * ψ (δ n) :=
      hmul (m n) (δ n) (hδpos n).le (lt_of_le_of_lt (hmδ n) hxε)
    have hcδ : c * δ n = ψ (δ n) := by
      rw [hc_def, hδψ, ← hN]
      field_simp [(hδpos n).ne']
    have hsplit : x = (m n : ℝ) * δ n + r n := by
      change x = (m n : ℝ) * δ n + (x - (m n : ℝ) * δ n)
      ring
    have hm0 : 0 ≤ (m n : ℝ) * δ n := mul_nonneg (Nat.cast_nonneg _) (hδpos n).le
    have hψx : ψ x = ψ ((m n : ℝ) * δ n) + ψ (r n) := by
      conv_lhs => rw [hsplit]
      exact hadd _ _ hm0 (lt_of_le_of_lt (hmδ n) hxε) (hr0 n)
        (lt_of_lt_of_le (hrlt n) (le_trans (hδle n) hx₀lt.le))
    rw [hψx, hmψ, ← hcδ]
    conv_lhs => rw [hsplit]
    ring
  -- the remainders are bounded by `(B + |c| x₀)/(n + 1)`, which tends to zero
  have hbound : ∀ n : ℕ, |ψ x - c * x| ≤ (B + |c| * x₀) / ((n : ℝ) + 1) := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN : ((n : ℝ) + 1) * δ n = x₀ := by
      change ((n : ℝ) + 1) * (x₀ / ((n : ℝ) + 1)) = x₀
      field_simp
    have hr1 : ((n + 1 : ℕ) : ℝ) * r n < ε := by
      push_cast
      calc ((n : ℝ) + 1) * r n < ((n : ℝ) + 1) * δ n := mul_lt_mul_of_pos_left (hrlt n) hn1
        _ = x₀ := hN
        _ < ε := hx₀lt
    have hr10 : 0 ≤ ((n + 1 : ℕ) : ℝ) * r n := mul_nonneg (Nat.cast_nonneg _) (hr0 n)
    have hb1 := hB _ hr10 hr1
    rw [hmul (n + 1) (r n) (hr0 n) hr1, abs_mul] at hb1
    push_cast at hb1
    rw [abs_of_pos hn1] at hb1
    have h1 : |ψ (r n)| ≤ B / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn1]
      linarith
    have h2 : |c * r n| ≤ |c| * x₀ / ((n : ℝ) + 1) := by
      rw [abs_mul, abs_of_nonneg (hr0 n), le_div_iff₀ hn1, ← hN]
      have := mul_le_mul_of_nonneg_left (hrlt n).le (abs_nonneg c)
      nlinarith
    rw [hstep n]
    calc |ψ (r n) - c * r n| ≤ |ψ (r n)| + |c * r n| := abs_sub _ _
      _ ≤ B / ((n : ℝ) + 1) + |c| * x₀ / ((n : ℝ) + 1) := add_le_add h1 h2
      _ = (B + |c| * x₀) / ((n : ℝ) + 1) := by ring
  have hlim : Tendsto (fun n : ℕ => (B + |c| * x₀) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (B + |c| * x₀)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp
  have h00 : |ψ x - c * x| ≤ 0 := ge_of_tendsto' hlim hbound
  have := abs_nonpos_iff.1 h00
  linarith

/-- A region `V` divides, by successive divisions into two disjoint pieces (`Div V V₁ V₂`), into
finitely many pieces whose totals `M` lie between `−ε` and `ε`. A definition (mathematics): a piece
whose total is below `ε` in size, or a region divided into two pieces each of which divides so. The
number of pieces is not fixed; it enters only the transitive argument of `law_from_point_amount`. -/
inductive DividesSmall {R : Type*} (Div : R → R → R → Prop) (M : R → ℝ) (ε : ℝ) : R → Prop
  | piece {V : R} : |M V| < ε → DividesSmall Div M ε V
  | split {V V₁ V₂ : R} : Div V V₁ V₂ → DividesSmall Div M ε V₁ → DividesSmall Div M ε V₂ →
      DividesSmall Div M ε V

/-- **LAW-1. The law each observer writes, from the author's point-amount hint: the curvature
total of every region that divides into pieces of small total (every bounded region of a
distribution with a density) is `G` times the complete amount inside it, with one `G` for every
observer; and only the first power of the clock rate keeps `G` the same for every observer.**

How the documents read it (`GR-Dec 3\doc6\derive\LAW_DERIVATION.md`, Steps 1 to 6 and section 8):
`R` is any type of regions of places at a moment (it may hold the regions of every arrangement at
once); `Div V V₁ V₂` says that `V` is divided into the disjoint pieces `V₁` and `V₂`; `K V` is the
curvature total of the region,
`K(V) = (C/4π) ∫_V (Σₙ Cₙ) √(−det ĝ) d³x`, the time–time curvature on M3,1 summed over `V` with the
volume of M3,1 per unit of A's time; `M V` is the complete amount of energy inside `V` in A's units,
`𝓜_inside(V)`; `φ` is the function of the hint H-P. For every such type, division, `K`, `M`, `φ`,
`G`, `ε`, `σ` and region `V₀` with the hypotheses below:

* (i) law (T): `K V = G · M V` for every region `V` that divides, by successive divisions into two
  disjoint pieces, into finitely many pieces whose totals lie between `−ε` and `ε` (`DividesSmall`);
* (ii) for every clock rate `f_p > 0` of an observer on a platform, `K V / f_p = G · (M V / f_p)`:
  the law in the units of the observer at `p` (durations and amounts converted by `f_p`, A3.2),
  with the same `G` (Q3, REF-G);
* (iii) for every exponent `k` and every positive clock rates `c₁ ≠ c₂`, with `G ≠ 0`:
  `c₁^(k−1)·G = c₂^(k−1)·G` exactly when `k − 1 = 0`. A conversion of each place's holding
  acceleration by the power `k` of the clock rate would give the constant `G·c^(k−1)` on the clock
  surface of rate `c` and `G·f_p^(1−k)` for the observer at `p` (LAW_DERIVATION Step 2, law1 (d));
  it is the same on every clock surface and for every observer only for the first power.

Hypotheses, with their labels:

* `hKadd`: the curvature total adds over every division (it is an integral over the region):
  mathematics, with the curvature as DEFINITION (the mathematical definition of curvature on M3,1;
  the author, 3 December 2026).
* `hMadd`: the complete amount adds over every division: DEFINITION (axiom A3, item 1; called in
  `complete_amount` and `complete_amount_measure`).
* `hHP`, the hint H-P: the curvature total of every region is a function of the complete amount
  inside it, by one function `φ` for every arrangement and every bounded region (CHECK-DERIV L-2
  (i); with `R` holding the regions of every arrangement, a region `V₀` of an arrangement then
  fixes `G` for every region of every arrangement, zero totals included; with `R` holding the
  regions of an arrangement alone the statement is L-2 (ii), and `V₀` must be a region of that
  arrangement). HINT, in the reading of
  LAW_DERIVATION Step 3 (an assistant's reading of a hint is the assistant's). It uses the totals
  only and places nothing.
  The author (24 November 2026): "In our model, we can represent the gravitational curvature in a gausian surface by a point mass."
  The author (25 November 2026): "We can take anything, and represent it with a point mass."
  The author (3 December 2026): "we just know that the curvature is determined by the potential energy's rest-energy equivalent."
* `hφ`: `φ` is bounded on the totals of the sign `σ` and of size below `ε`. In the physics this is
  not a further hypothesis: it is DERIVED from the class (CHECK-DERIV L-1): each such total is that
  of a half-ball whose volume is at most a multiple of the total, and the curvature total of a
  region is at most its volume times a bound of `√(det h)·Δ_h f`, since the clock rate has two and
  the rulers one continuous derivative. No regularity hypothesis is needed.
* `hε`, `hσ`, `hreach`, `hopp`: the class (form (b): an arbitrary distribution of energy whose
  density is continuous and not zero at some place, of the sign `σ`; LAW_DERIVATION Step 4,
  CHECK-DERIV L-6). Every pair of totals of the sign `σ` and of size below `ε` is reached by
  disjoint pieces (two half-balls on the two sides of a plane through that place, their radii chosen
  apart); and where a total `−σ·b` of the other sign occurs (`0 < b < ε`), the pair of totals `σ·b`
  and `−σ·b` is reached by disjoint pieces (the instance `a = b` of CHECK-DERIV L-6's pairs `a > 0`
  and `−b` with `0 ≤ a − b < ε`). With `σ = −1` the same statement covers a density that is negative
  at that place.
* `hV₀`, `hM₀`, `hobs`: OBSERVED (D12: `r²|a| → G𝓜` at infinite distance; CONSTANTS P10;
  LAW_DERIVATION Step 5): on a region `V₀` that holds all the energy of its arrangement, divides
  into pieces of total in `(−ε, ε)` and has a total that is not zero, the curvature total is `G`
  times the amount; this region alone fixes the constant.

The step from additivity to linearity is `additive_near_zero_linear` (Cauchy); the number of pieces
of a division is used only inside this transitive argument, and the argument needs it.

Class (G3): every type of regions, every division, every curvature total and every complete amount
that add over it, every `φ`, `G`, `ε`, every sign `σ`; no space, body, centre, number of bodies,
chosen clock, chosen power, value or special place is in a hypothesis. What the theorem does not
derive: H-P itself (the author's hint; LAW_DERIVATION section 9, item 1). Nothing of general
relativity is a premise or is compared. -/
theorem law_from_point_amount {R : Type*} (Div : R → R → R → Prop) (K M : R → ℝ) (φ : ℝ → ℝ)
    (G ε σ : ℝ) (V₀ : R)
    (hKadd : ∀ V V₁ V₂, Div V V₁ V₂ → K V = K V₁ + K V₂)
    (hMadd : ∀ V V₁ V₂, Div V V₁ V₂ → M V = M V₁ + M V₂)
    (hHP : ∀ V, K V = φ (M V))
    (hε : 0 < ε)
    (hσ : σ = 1 ∨ σ = -1)
    (hφ : ∃ B, ∀ y, 0 ≤ σ * y → |y| < ε → |φ y| ≤ B)
    (hreach : ∀ a b, 0 ≤ σ * a → |a| < ε → 0 ≤ σ * b → |b| < ε →
      ∃ V V₁ V₂, Div V V₁ V₂ ∧ M V₁ = a ∧ M V₂ = b)
    (hopp : ∀ b, 0 < b → b < ε → (∃ V, M V = -(σ * b)) →
      ∃ W W₁ W₂, Div W W₁ W₂ ∧ M W₁ = σ * b ∧ M W₂ = -(σ * b))
    (hV₀ : DividesSmall Div M ε V₀) (hM₀ : M V₀ ≠ 0) (hobs : K V₀ = G * M V₀) :
    (∀ V, DividesSmall Div M ε V → K V = G * M V) ∧
    (∀ V, DividesSmall Div M ε V → ∀ fp : ℝ, 0 < fp → K V / fp = G * (M V / fp)) ∧
    (∀ k c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → c₁ ≠ c₂ → G ≠ 0 →
      (c₁ ^ (k - 1) * G = c₂ ^ (k - 1) * G ↔ k - 1 = 0)) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : ∀ y, |σ * y| = |y| := fun y => by
    rcases hσ with rfl | rfl <;> simp
  -- φ read along the sign σ is additive on [0, ε)
  set ψ : ℝ → ℝ := fun x => φ (σ * x) with hψ
  have hψadd : ∀ a b, 0 ≤ a → a < ε → 0 ≤ b → b < ε → ψ (a + b) = ψ a + ψ b := by
    intro a b ha haε hb hbε
    obtain ⟨V, V₁, V₂, hD, h1, h2⟩ := hreach (σ * a) (σ * b)
      (by rw [← mul_assoc, hσσ, one_mul]; exact ha) (by rw [hσabs, abs_of_nonneg ha]; exact haε)
      (by rw [← mul_assoc, hσσ, one_mul]; exact hb) (by rw [hσabs, abs_of_nonneg hb]; exact hbε)
    have hMV : M V = σ * (a + b) := by rw [hMadd V V₁ V₂ hD, h1, h2]; ring
    have := hKadd V V₁ V₂ hD
    rw [hHP, hHP V₁, hHP V₂, hMV, h1, h2] at this
    simpa [hψ] using this
  have hψb : ∃ B, ∀ x, 0 ≤ x → x < ε → |ψ x| ≤ B := by
    obtain ⟨B, hB⟩ := hφ
    refine ⟨B, fun x hx hxε => hB (σ * x) ?_ ?_⟩
    · rw [← mul_assoc, hσσ, one_mul]; exact hx
    · rw [hσabs, abs_of_nonneg hx]; exact hxε
  obtain ⟨c, hcψ⟩ := additive_near_zero_linear ψ hε hψadd hψb
  set k := c * σ with hk
  -- the law on every piece of total below ε
  have hsame : ∀ y, 0 ≤ σ * y → |y| < ε → φ y = k * y := by
    intro y hy hyε
    have e : φ y = ψ (σ * y) := by simp [hψ, ← mul_assoc, hσσ]
    rw [e, hcψ (σ * y) hy (lt_of_le_of_lt (le_abs_self _) (by rw [hσabs]; exact hyε)), hk]
    ring
  have hsmall : ∀ V, |M V| < ε → K V = k * M V := by
    intro V hV
    rw [hHP]
    by_cases hs : 0 ≤ σ * M V
    · exact hsame _ hs hV
    · replace hs := not_le.mp hs
      -- the total `M V = −σ b` with `b = |M V|`, next to a piece of total `σ b`
      set b := -(σ * M V) with hbdef
      have hb0 : 0 < b := by rw [hbdef]; linarith
      have hbε : b < ε := by
        have : |M V| = b := by
          rw [hbdef, ← hσabs, abs_of_neg hs]
        rw [← this]; exact hV
      have hMVb : M V = -(σ * b) := by
        rw [hbdef]
        linear_combination (-(M V)) * hσσ
      obtain ⟨W, W₁, W₂, hD, h1, h2⟩ := hopp b hb0 hbε ⟨V, hMVb⟩
      have hMW : M W = 0 := by rw [hMadd W W₁ W₂ hD, h1, h2]; ring
      have h0 : φ 0 = 0 := by
        have := hsame 0 (by simp) (by simpa using hε)
        simpa using this
      have hpos : φ (σ * b) = k * (σ * b) :=
        hsame _ (by rw [← mul_assoc, hσσ, one_mul]; exact hb0.le)
          (by rw [hσabs, abs_of_pos hb0]; exact hbε)
      have := hKadd W W₁ W₂ hD
      rw [hHP, hHP W₁, hHP W₂, hMW, h1, h2, h0, hpos] at this
      rw [hMVb]
      linarith
  have hall : ∀ V, DividesSmall Div M ε V → K V = k * M V := by
    intro V hV
    induction hV with
    | piece hp => exact hsmall _ hp
    | split hD _ _ ih1 ih2 =>
      rw [hKadd _ _ _ hD, hMadd _ _ _ hD, ih1, ih2]
      ring
  have hkG : k = G := by
    have h := hall V₀ hV₀
    rw [hobs] at h
    exact (mul_right_cancel₀ hM₀ h).symm
  rw [hkG] at hall
  refine ⟨hall, fun V hV fp _ => by rw [hall V hV]; ring, ?_⟩
  intro k' c₁ c₂ h1 h2 h12 hG
  constructor
  · intro heq
    have hpow : c₁ ^ (k' - 1) = c₂ ^ (k' - 1) := mul_right_cancel₀ hG heq
    by_contra hz
    exact h12 ((Real.rpow_left_inj h1.le h2.le hz).mp hpow)
  · intro hk1
    rw [hk1, Real.rpow_zero, Real.rpow_zero]

end Proofs.General.Source

/-! ## The axioms of every theorem -/

#print axioms Proofs.General.Source.pieces_add_up
#print axioms Proofs.General.Source.complete_amount
#print axioms Proofs.General.Source.complete_amount_measure
#print axioms Proofs.General.Source.additive_near_zero_linear
#print axioms Proofs.General.Source.law_from_point_amount

/-! ## Added 4 December 2026: the amount of energy that is not at the elements (Document 6, 3.2 (vii))

Added at the end of the file, so that no line above moves. The claim: `amount_not_at_elements`.
The physics proof is Document 6's section 7.1, step 10. Which of Einstein's objects it tests: none.
-/


namespace Proofs.General.Source

/-- **The amount of energy that is not at the elements: its total is exact, for every build-up of
every finite set of elements.**

For every finite set of elements `i` (any number of them), every build-up `s ∈ [0, 1]` of their
amounts `m_i(s)`, each read by the observer on a platform at its element in its own units, and of
the clock rates `f_i(s)` at the elements, with derivatives `m_i′`, `f_i′` on `[0, 1]` and each `f_i′`
continuous there, and every complete amount `𝓜(s)` in A's units, with the hypotheses

* `hM`, `d𝓜/ds = Σ_i f_i·dm_i/ds`: A3.2 in its differential form, each amount added at an element,
  read there, comes to `f_i` times it in A's units (DEFINITION);
* `hM0`, `hm0`, the build starts from nothing, `𝓜(0) = 0` and `m_i(0) = 0` (DEFINITION of a
  build-up);
* `hm`, `hf`, `hf'c`: mathematics;

the part of the complete amount that is not at the elements is
`𝓜(1) − Σ_i f_i(1)·m_i(1) = −∫₀¹ Σ_i m_i(s)·f_i′(s) ds`. Its total is fixed by the build-up; where
it sits is not placed (the totals are used, never a placement of a potential energy's rest-energy
equivalent). Proof: `d/ds(𝓜 − Σ_i f_i m_i) = −Σ_i m_i f_i′`, and the fundamental theorem of
calculus.

Class (G3): every finite set of elements, every build-up with these derivatives, every clock rate
at the elements, every arrangement; no body, centre, number of bodies, chosen clock, power or
special place. GENERAL. The `0` and `1` are the ends of the build-up's parameter (labels); the
derivatives at the ends are two-sided (`HasDerivAt`), and every build-up with one-sided derivatives
there extends past its ends with them, so none is left out. Which of Einstein's objects it tests:
none. The premise of general relativity it touches (Document 6, 3.2: E2): that the source needs the
place of every energy. Here the part of the complete amount that is not at the elements has an exact
total, fixed by the build-up, and the statement places it nowhere. Gate: G1 Document 6, 3.2 (vii)
(and the exact total of its
"not yet understood" item on where a potential energy sits); G2 not given by `complete_amount`
(which shares entries among pieces; it has no build-up and no clock rate); G3 GENERAL; G4 pass; G5
pass; G6 it weakens nothing on file; G7 needed: without it 3.2 (vii) of Document 6 has no Lean
statement; G8 N (one new general proof); G9 its physics proof is Document 6's section 7.1, step
10, no new physics proof. -/
theorem amount_not_at_elements {ι : Type*} [Fintype ι] (M : ℝ → ℝ) (m f m' f' : ι → ℝ → ℝ)
    (hm : ∀ i, ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (m i) (m' i s) s)
    (hf : ∀ i, ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (f i) (f' i s) s)
    (hf'c : ∀ i, ContinuousOn (f' i) (Set.uIcc 0 1))
    (hM : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt M (∑ i, f i s * m' i s) s)
    (hM0 : M 0 = 0) (hm0 : ∀ i, m i 0 = 0) :
    M 1 - ∑ i, f i 1 * m i 1 = -∫ s in (0 : ℝ)..1, ∑ i, m i s * f' i s := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => M s - ∑ i, f i s * m i s) (-∑ i, m i s * f' i s) s := by
    intro s hs
    have hsum : HasDerivAt (fun s => ∑ i, f i s * m i s)
        (∑ i, (f' i s * m i s + f i s * m' i s)) s := by
      have := HasDerivAt.sum (u := Finset.univ) fun i _ => (hf i s hs).mul (hm i s hs)
      convert this using 1
      funext t
      simp [Finset.sum_apply]
    refine ((hM s hs).sub hsum).congr_deriv ?_
    simp only [Finset.sum_add_distrib]
    have : ∑ i, f' i s * m i s = ∑ i, m i s * f' i s :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]
    ring
  have hcont : ContinuousOn (fun s => -∑ i, m i s * f' i s) (Set.uIcc 0 1) := by
    refine (continuousOn_finsetSum _ fun i _ => ?_).neg
    exact (HasDerivAt.continuousOn (fun s hs => hm i s hs)).mul (hf'c i)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_neg] at hint
  simp only [hM0, hm0, mul_zero, Finset.sum_const_zero, sub_zero] at hint
  linarith

end Proofs.General.Source

#print axioms Proofs.General.Source.amount_not_at_elements
