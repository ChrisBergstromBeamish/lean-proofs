import Shared.FrameDomain

/-!
Receiver side of the dark matter candidate. This is the dependency slice of
DM.source_required from the public ObservationDark16D.lean source shipped
in docs/dark-matter-overview/index.html of yang-mass-gap at 4ba1c0d.
Source file SHA-256 1f40bae33e2b9d11e1c704da00523f7ab4886ac3084d88692fc08e6e2ca30c8b.

The event and internal quotient come from Shared.FrameDomain, exactly as
for RegionalWave. The same product is written out in Point. Only the
necessary condition for a direct record is used. Catalogue completeness,
the occurrence of a particular outcome and any interpretation of energy
as a contribution to gravity are separate physical inputs.
-/

noncomputable section

def Premise.Geometry.proj (g : Premise.Geometry.G) : Premise.Geometry.InternalSpace :=
  QuotientGroup.mk g

namespace DM
open Premise.Geometry

abbrev Base := Premise.Geometry.Event
abbrev Fibre := Premise.Geometry.InternalSpace
abbrev Point := Base × Fibre
abbrev Wave := Point → ℂ
abbrev Lifted (w : Base → ℂ) : Wave := fun y => w y.1

inductive Carrier where
  | photon | electrostatic | weak | strong
  deriving DecidableEq, Fintype

/-- Input quadrature for an internal contraction on the actual quotient. -/
structure Grid (n : ℕ) where
  node : Fin n → Fibre
  wt : Fin n → ℝ
  pos : ∀ i, 0 < wt i
  unit : ∑ i, wt i = 1

/-- Signed excess intensity, stored as a complex number with zero imaginary part. -/
def cross (u v : Base → ℂ) (x : Base) : ℂ :=
  ((2 * (star (u x) * v x).re : ℝ) : ℂ)

/-- Internal contraction against a specified profile on the quotient. -/
def project {n : ℕ} (g : Grid n) (y : Fibre → ℂ) (w : Wave) (x : Base) : ℂ :=
  ∑ i, (g.wt i : ℂ) * star (y (g.node i)) * w (x, g.node i)

/-- Mean zero for this quadrature, expressed in the conjugate convention of project. -/
def Balanced {n : ℕ} (g : Grid n) (y : Fibre → ℂ) : Prop :=
  (∑ i, (g.wt i : ℂ) * star (y (g.node i))) = 0

theorem project_lifted {n : ℕ} (g : Grid n) (y : Fibre → ℂ) (f : Base → ℂ)
    (x : Base) (hy : Balanced g y) : project g y (Lifted f) x = 0 := by
  unfold Balanced at hy
  change (∑ i, (g.wt i : ℂ) * star (y (g.node i)) * f x) = 0
  rw [← Finset.sum_mul, hy, zero_mul]

/-- A nonzero coefficient in a balanced channel requires internal variation at this event. -/
theorem project_ne_requires_variation {n : ℕ} (g : Grid n) (y : Fibre → ℂ)
    (w : Wave) (x : Base) (hy : Balanced g y) (hp : project g y w x ≠ 0) :
    ∃ q r : Fibre, w (x, q) ≠ w (x, r) := by
  by_contra! h
  apply hp
  let q : Fibre := Premise.Geometry.proj 1
  calc
    project g y w x = project g y (Lifted (fun z => w (z, q))) x := by
      unfold project Lifted
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h (g.node i) q]
    _ = 0 := project_lifted g y _ x hy

/-- All nonzero values lie in a bounded open interval of coordinate time. -/
def Temporary (f : Base → ℂ) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∀ x, f x ≠ 0 → a < x.1 ∧ x.1 < b

/-- h/(2π), in J s, using h = 6.62607015 × 10⁻³⁴ exactly. -/
def grain : ℝ := (662607015 / 10 ^ 42) / (2 * Real.pi)

/-- b is the whole packet vector Uz after combination in action coordinates. -/
def packetAction {n : ℕ} (b : Fin n → ℂ) : ℝ := ∑ k, ‖b k‖ ^ 2

def OnLattice {n : ℕ} (b : Fin n → ℂ) : Prop :=
  ∃ N : ℕ, packetAction b = (N : ℝ) * grain

def clockGamma (u : ℝ) : ℝ := 1 / Real.sqrt (1 - u ^ 2 / (299792458 : ℝ) ^ 2)

/-- A scalar profile must respect all linked returns, including mixed ones. -/
def LinkedProfile (v : Wave) : Prop :=
  ∀ (x : Base) (a h : G), h ∈ H → v (x, proj a) = v (x, proj (a * h))

/-- Tests on a complete configuration. Each packet map returns the entire
physical vector in the chosen finite action coordinates. The declarations of
which packets and readings apply are part of the supplied physical model. -/
structure AdmissionRule where
  packets : ℕ
  dim : Fin packets → ℕ
  packet : (l : Fin packets) → Wave → Fin (dim l) → ℂ
  geometry : Wave → Wave → Prop
  needsStanding : Fin packets → Wave → Prop
  standing : Fin packets → Wave → Prop
  total : Wave → ℝ
  factor : Wave → Base → ℝ
  reading : Wave → Base → ℝ → ℝ
  extraTotals : Set (Wave → ℝ)
  joint : Wave → Wave → Prop
  records : Wave → Wave → Prop

structure Gates where
  pre : Wave
  post : Wave
  rule : AdmissionRule

/-- The closed energy and each matched clock reading are tested on this
candidate separately. No weighting or averaging enters the test. -/
def EnergyBalance (g : Gates) : Prop :=
  g.rule.total g.post = g.rule.total g.pre ∧
  (∀ (P : Base) (u : ℝ), 0 ≤ u → u < 299792458 →
    g.rule.factor g.post P * g.rule.reading g.post P u / clockGamma u =
      g.rule.total g.post) ∧
  (∀ Y ∈ g.rule.extraTotals, Y g.post = Y g.pre)

def Pass (g : Gates) : Prop :=
  LinkedProfile g.pre ∧ LinkedProfile g.post ∧ g.rule.geometry g.pre g.post ∧
  (∀ l, g.rule.needsStanding l g.post → g.rule.standing l g.post) ∧
  (∀ l, OnLattice (g.rule.packet l g.post)) ∧ EnergyBalance g ∧
  g.rule.joint g.pre g.post ∧ g.rule.records g.pre g.post

variable {m r : ℕ}

section
variable (g : Fin m → Gates) (A : Fin m → Fin r → ℂ)

open scoped Classical in
def weight (j : Fin m) : ℝ :=
  if Pass (g j) then ‖∑ i, A j i‖ ^ 2 else 0

def normalizer : ℝ := ∑ j, weight g A j

/-- This total function is a probability law only when its normalizer is
positive. At zero total, real division returns zero and there is no draw. -/
def odds (j : Fin m) : ℝ := weight g A j / normalizer g A

theorem weight_nonneg (j : Fin m) : 0 ≤ weight g A j := by
  unfold weight
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem weight_pos_iff (j : Fin m) :
    0 < weight g A j ↔ Pass (g j) ∧ (∑ i, A j i) ≠ 0 := by
  by_cases h : Pass (g j) <;> simp [weight, h, sq_pos_iff]

theorem normalizer_pos_iff :
    0 < normalizer g A ↔ ∃ j, Pass (g j) ∧ (∑ i, A j i) ≠ 0 := by
  unfold normalizer
  rw [Finset.sum_pos_iff_of_nonneg (fun j _ => weight_nonneg g A j)]
  simp only [weight_pos_iff, Finset.mem_univ, true_and]

theorem normalizer_pos (j : Fin m) (hp : Pass (g j)) (ha : (∑ i, A j i) ≠ 0) :
    0 < normalizer g A :=
  (normalizer_pos_iff g A).2 ⟨j, hp, ha⟩

theorem odds_pos_iff (j : Fin m) :
    0 < odds g A j ↔ Pass (g j) ∧ (∑ i, A j i) ≠ 0 := by
  constructor
  · intro h
    apply (weight_pos_iff g A j).1
    by_contra! hn
    have hz := le_antisymm hn (weight_nonneg g A j)
    simp [odds, hz] at h
  · rintro ⟨hp, ha⟩
    exact div_pos ((weight_pos_iff g A j).2 ⟨hp, ha⟩) (normalizer_pos g A j hp ha)

end

open scoped Classical

structure Source where
  occupied : Wave
  u : Base → ℂ
  v : Base → ℂ
  incident : Option Carrier

def Source.wave (s : Source) : Wave :=
  fun y => s.occupied y + (s.u y.1 + s.v y.1)

def Source.interference (s : Source) : Base → ℂ := cross s.u s.v

variable {n : ℕ} {g : Grid n}

/-- The standing and receiving tests are supplied by the catalogue.
Here a real, fixed profile has no constant part and has unit norm. -/
structure Mode (g : Grid n) where
  shape : Fibre → ℂ
  realShape : ∀ ξ, (shape ξ).im = 0
  balanced : Balanced g shape
  unit : (∑ i, (g.wt i : ℂ) * star (shape (g.node i)) * shape (g.node i)) = 1

def Mode.coeff (Y : Mode g) (w : Wave) (x : Base) : ℂ :=
  project g Y.shape w x

/-- One resolved receiver profile, one source analyser, two transfer columns.
The index c is a carrier type. link can include the product along a relay.
The catalogue supplies lengths, phase, delivery, and all permissions. -/
structure Route (g : Grid n) where
  fromPoint : Base
  analyser : Mode g
  carrier : Carrier
  link : Carrier → ℂ
  permitA : Carrier → Prop
  permitB : Carrier → Prop
  columnA : Carrier → Wave
  columnB : Carrier → Wave

/-- When the source is itself the incident carrier, the occupied mode
can belong to the receiver. A matched incident wave uses its scalar
projection. An untagged source enters A through an occupied mode. -/
def meanAmp (g : Grid n) (w : Wave) (x : Base) : ℂ :=
  ∑ i, (g.wt i : ℂ) * w (x,g.node i)

def Route.receiveInput (l : Route g) (s : Source) : ℂ :=
  if s.incident = some l.carrier then meanAmp g s.wave l.fromPoint
  else l.analyser.coeff s.wave l.fromPoint

def Route.A (l : Route g) (s : Source) (Z : Mode g) (x : Base) : ℂ :=
  if l.permitA l.carrier then
    l.link l.carrier * Z.coeff (l.columnA l.carrier) x *
      l.receiveInput s
  else 0

def Route.B (l : Route g) (s : Source) (Z : Mode g) (x : Base) : ℂ :=
  if l.permitB l.carrier ∧ Temporary s.interference then
    l.link l.carrier * Z.coeff (l.columnB l.carrier) x *
      s.interference l.fromPoint
  else 0

theorem Route.a_required (l : Route g) (s : Source) (Z : Mode g) (x : Base)
    (h : l.A s Z x ≠ 0) :
    l.permitA l.carrier ∧ l.link l.carrier ≠ 0 ∧
    Z.coeff (l.columnA l.carrier) x ≠ 0 ∧
    l.receiveInput s ≠ 0 := by
  by_cases hp : l.permitA l.carrier
  · simp only [Route.A, ite_eq_left hp] at h
    exact ⟨hp, left_ne_zero_of_mul (left_ne_zero_of_mul h),
      right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩
  · exact (h (by simp [Route.A,hp])).elim

theorem Route.b_required (l : Route g) (s : Source) (Z : Mode g) (x : Base)
    (h : l.B s Z x ≠ 0) :
    l.permitB l.carrier ∧ l.link l.carrier ≠ 0 ∧
    Z.coeff (l.columnB l.carrier) x ≠ 0 ∧ Temporary s.interference ∧
    s.interference l.fromPoint ≠ 0 := by
  by_cases hp : l.permitB l.carrier ∧ Temporary s.interference
  · simp only [Route.B, ite_eq_left hp] at h
    exact ⟨hp.1, left_ne_zero_of_mul (left_ne_zero_of_mul h),
      right_ne_zero_of_mul (left_ne_zero_of_mul h), hp.2, right_ne_zero_of_mul h⟩
  · exact (h (by simp only [Route.B, ite_eq_right hp])).elim

/-- Complete orthogonal endpoints. The pre and post wave are read through
the same receiver. The outcome gates must refer to the same initial state. -/
structure Trial (g : Grid n) (m r : ℕ) where
  gate : Fin m → Gates
  common : ∀ i j, (gate i).pre = (gate j).pre
  receiver : Mode g
  atPoint : Base
  ready : Prop
  label : ℂ → ℕ
  carried : Fin m → Bool
  quiet : Fin m → Fin r → ℂ
  route : Fin m → Fin r → Route g

namespace Trial
variable (T : Trial g m r) (s : Source) (j : Fin m)

def partA : ℂ := ∑ i, (T.route j i).A s T.receiver T.atPoint
def partB : ℂ := ∑ i, (T.route j i).B s T.receiver T.atPoint

def amp (i : Fin r) : ℂ :=
  if T.carried j then (T.route j i).A s T.receiver T.atPoint +
    (T.route j i).B s T.receiver T.atPoint else T.quiet j i

def changed : Prop :=
  T.label (T.receiver.coeff (T.gate j).post T.atPoint) ≠
    T.label (T.receiver.coeff (T.gate j).pre T.atPoint)

def report : Prop := T.ready ∧ T.carried j = true ∧ T.changed j

def supported : Prop := T.report j ∧ 0 < odds T.gate (T.amp s) j

/-- Activation tests, expressed entirely in unnormalized amplitudes. -/
def testA : Prop := T.report j ∧ Pass (T.gate j) ∧ T.partA s j ≠ 0 ∧
    T.partA s j ≠ -T.partB s j
def testB : Prop := T.report j ∧ Pass (T.gate j) ∧ T.partB s j ≠ 0 ∧
    T.partA s j ≠ -T.partB s j

theorem carried_sum (h : T.carried j = true) :
    ∑ i, T.amp s j i = T.partA s j + T.partB s j := by
  simp only [amp, h, ite_true, Finset.sum_add_distrib, partA, partB]

theorem supported_iff : T.supported s j ↔ T.testA s j ∨ T.testB s j := by
  constructor
  · rintro ⟨hr,hp⟩
    obtain ⟨hg,ha⟩ := (odds_pos_iff T.gate (T.amp s) j).mp hp
    rw [T.carried_sum s j hr.2.1] at ha
    have hd : T.partA s j ≠ -T.partB s j := fun h => ha (by rw [h,neg_add_cancel])
    by_cases a : T.partA s j = 0
    · right
      exact ⟨hr,hg,fun b => ha (by rw [a,b,add_zero]),hd⟩
    · exact Or.inl ⟨hr,hg,a,hd⟩
  · intro h
    have H : T.report j ∧ Pass (T.gate j) ∧ T.partA s j ≠ -T.partB s j := by
      rcases h with h|h <;> exact ⟨h.1,h.2.1,h.2.2.2⟩
    refine ⟨H.1, (odds_pos_iff _ _ _).2 ⟨H.2.1, ?_⟩⟩
    rw [T.carried_sum s j H.1.2.1]
    exact fun hz => H.2.2 (eq_neg_of_add_eq_zero_left hz)

theorem activeA (h : T.testA s j) :
    ∃ i, (T.route j i).A s T.receiver T.atPoint ≠ 0 := by
  by_contra! hn
  exact h.2.2.1 (by simp [partA,hn])

theorem activeB (h : T.testB s j) :
    ∃ i, (T.route j i).B s T.receiver T.atPoint ≠ 0 := by
  by_contra! hn
  exact h.2.2.1 (by simp [partB,hn])

theorem needs_internal (h : T.supported s j) :
    T.changed j ∧ ∃ i, let l := T.route j i
      l.link l.carrier ≠ 0 ∧
      ((l.permitA l.carrier ∧ T.receiver.coeff (l.columnA l.carrier) T.atPoint ≠ 0 ∧
        l.receiveInput s ≠ 0) ∨
       (l.permitB l.carrier ∧ T.receiver.coeff (l.columnB l.carrier) T.atPoint ≠ 0 ∧
        Temporary s.interference ∧ s.interference l.fromPoint ≠ 0)) := by
  refine ⟨h.1.2.2, ?_⟩
  rcases (T.supported_iff s j).mp h with a | b
  · obtain ⟨i,hi⟩ := T.activeA s j a
    obtain ⟨hp,hl,hz,hy⟩ := Route.a_required _ _ _ _ hi
    exact ⟨i,hl,Or.inl ⟨hp,hz,hy⟩⟩
  · obtain ⟨i,hi⟩ := T.activeB s j b
    obtain ⟨hp,hl,hz,ht,hx⟩ := Route.b_required _ _ _ _ hi
    exact ⟨i,hl,Or.inr ⟨hp,hz,ht,hx⟩⟩

end Trial

abbrev Catalogue (g : Grid n) := (m r : ℕ) → Trial g m r → Source → Prop

def Direct (C : Catalogue g) (s : Source) : Prop :=
  ∃ (m r : ℕ) (T : Trial g m r), C m r T s ∧ ∃ j, T.supported s j

/-- For an ordinary source, a direct response needs internal variation
or a nonzero transient cross term. The source may itself be a carrier.
These raw source-side opportunities alone need not suffice. -/
theorem source_required {C : Catalogue g} {s : Source} (hd : Direct C s)
    (ordinary : s.incident = none) :
    (∃ (x : Base) (a b : Fibre), s.wave (x,a) ≠ s.wave (x,b)) ∨
    (Temporary s.interference ∧ ∃ x, s.interference x ≠ 0) := by
  obtain ⟨m,r,T,_,j,hj⟩ := hd
  obtain ⟨_,i,_,hor⟩ := T.needs_internal s j hj
  rcases hor with ⟨_,_,hy⟩|⟨_,_,ht,hx⟩
  · left
    let l := T.route j i
    have H : l.analyser.coeff s.wave l.fromPoint ≠ 0 := by
      simpa only [Route.receiveInput, ordinary, reduceCtorEq, ite_false] using hy
    exact ⟨l.fromPoint, project_ne_requires_variation _ _ _ _ l.analyser.balanced H⟩
  · exact Or.inr ⟨ht,_,hx⟩

end DM
end
