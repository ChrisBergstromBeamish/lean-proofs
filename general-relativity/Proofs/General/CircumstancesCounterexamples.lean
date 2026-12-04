import Mathlib
import Proofs.General.Circumstances

/-!
# Two general counterexamples: one fixed number where the integral of f · dr is not zero

One fixed number held as the amount of energy breaks the conservation laws wherever the integral of
f · dr between the observers is not zero. Between places whose clock rates differ, a closed cycle of
a probe and light returns more energy than it takes in the account of the fixed number, and it
returns exactly what it takes in the account of the variable 𝓜/f. For observers in relative motion,
with each body's energy held as one fixed number, the momentum balance of bodies that exchange
energy is kept exactly when nothing is exchanged.

Module `Proofs.General.CircumstancesCounterexamples` (LEAN-CE, Document 3, 3 December 2026).
Imports Mathlib and `Proofs.General.Circumstances` (circumstance (i) itself,
`fixed_amount_conserved_iff_fdr_zero`); through it the statements called here:
`Proofs.General.Clock` (CS-1 for every space `balance_iff_clockStep_anySpace`, CS-2
`fdr_integral_eq_log_ratio`), `Proofs.General.Motion` (T1 `free_amount_constant_from_conservation`,
`energyFactor`, `energyFactor_facts`, M-4 `moving_observer_reads`), `Proofs.General.Scale`
(`fdrIntegral`) and `Proofs.SR.FromConservation` (SR-1: `gam`, `gam_pos`, `gam_sq`, `gam_zero`,
SR-L5 `coeff_eq_gam`, SR-L7 `compose_inside`, SR-L16 `energy_momentum_change_of_frame` and
`balance_kept_in_every_frame`). No existing file is changed. The derivation is
`doc3\derive\CE_I.md` (DERIVE-CE-I, corrected by CE-I-FIX after its independent check CHECK-CE-I);
the targets are `reviews\CE-I-FIX_HANDBACK.md` section 2 (CE-L2 and CE-L3).

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last
section prints the axioms of every theorem.

The author (3 December 2026, msg_1246): "Then, provide a worked example of a counter example for each situation above that shows how Einstiens field equations would break conservation laws."

The author (3 December 2026, msg_1189): "The counter example has to be a general case. But, you can add an none load bearing illustrative, toy examples and toy calculation of a simple counter example that illustrated the generatic counter-example."

The author (3 December 2026, msg_1198): "Every lean proof must prove that it is general."

The author (3 December 2026, msg_1248): "This would violate the f dot dr requirement of all frames of all objects in the frame of reference that we're calculating."

## The object tested

Object (2) of Einstein's three: the one fixed number his derivation writes for the amount of
energy, fixed at infinite distance and the same for every observer (Document 2's exhibit,
`doc2/EXHIBIT.md`; IMPORT, comparison side, named and not used). It is the object under test and
never a premise: every statement below holds for every value of it. In CE-L2 it enters as the
conversion of the readings: Lemma 0 shows that holding one number as the amount in every observer's
law converts every reading at one scale `σ` (`σ = 1` for the number fixed at infinite distance,
`σ = f(p)` for the number fixed in the units of the observer at `p`); conjunct (iii) takes every
conversion `c` of the place instead; conjunct (iv) takes the number that the holder of a box holds
for its moving contents (P20). In CE-L3 it enters as the numbers `h i` that every observer holds as
the energies of the bodies.

## The claims

* **CE-L2 `constant_runs_a_machine_that_creates_energy`** (CE_I Theorem CE-I-F and Theorem CE-I-C;
  CE-I-FORCE). For every real inner-product space of places and every clock rate `f` of the place:
  (0) with the variable, each reading converted by the clock rate at its place, the five legs of
  the probe-and-light cycle between the ends of every path with the clock step add to zero, for
  every probe and every light; (i) Lemma 0; (ii) with each reading converted by one scale `σ`, the
  same cycle returns `σε(W/C² − 1 + e^(−W/C²))`, `W/C²` the integral of f · dr from `a` to `b`
  (`fdrIntegral`); for `σ > 0` and `ε > 0` it is positive exactly when `W ≠ 0` (for every `σ`, `ε`
  it has the sign of `σε` exactly then: `cycle_sign_every`), and for `σ ≠ 0` and `ε ≠ 0` it is zero
  exactly where `W` is; (iii) for
  every finite set of stores and every conversion `c`, every pattern of energies left with
  `Σ e·E = 0` has `Σ c·E = 0` exactly when `c/e` is the same for every store (any energy factor
  `e`: the clock rate `f` for stores on platforms, `γ f` for stores at rest with observers in
  motion, so that M3 is an instance), the light sent between stores realizes the failure, and with
  `e = f` and one scale this holds exactly when `f` is the same at all the places, exactly when the
  integral of f · dr is zero between any of them; joined with Lemma 0, a conversion closes every
  pattern with `Σ f·E = 0` (the pattern every closed cycle leaves) and holds one number as the
  amount exactly when `f` is the same at all the places; (iv)
  the box cycle: the fixed number's account is `μ_c C² (γ_s − 1)(f_b − f_a)`, the variable's is 0.
* **CE-L3 `fixed_number_balance_kept_iff_nothing_exchanged`** (CE_I M1, M2, M1.4, M1.5;
  CE-I-MOTION). For any number of bodies before and after an exchange, any fixed numbers, the
  fixed numbers' balances kept on a platform `S`, and each body's momentum held as its fixed number
  times its velocity (A3-M, a named hypothesis): (a) the exact defect of the momentum balance read
  by the observers moving at `V`, on a line; (b) it is zero for every `V` of an open interval of
  speeds exactly when nothing is exchanged, velocity by velocity, and then it is zero for every
  `V`; (c) the energies the moving observers read minus the fixed numbers,
  `(γ_V − 1)H − γ_V V P`, before and after alike, and `H(e^(ln γ_V) − 1) > 0` where `P = 0`; (d)
  all of it for velocities in every real inner-product space: the defect in every direction, its
  component along a unit direction (the line formula with the components), the iff along every
  direction that separates the velocities, such a direction whenever velocities differ, the iff
  for every relative velocity in every direction, and the variable's balances kept for every
  relative velocity in every direction (on a line `balance_kept_in_every_frame`); (e) where
  something is exchanged, the balance holds at no more than `K − 3` nonzero speeds along a
  separating direction, `K` the number of distinct velocities, and `K` is at least 3. Without A3-M,
  with each body's momentum one vector for every observer, the balance kept on `S` is kept for
  every `V` (the last conjunct): no failure follows.

## The class

Every real inner-product space of places and of velocities: the three distance coordinates of the
documents are one instance, the specific case the author allows. Every clock rate `f > 0` of a
still arrangement (every arrangement of energy that does not change in time, N bodies of arbitrary
shape; the bodies enter only through `f`, and none is named), every path with the clock step,
every probe and every light, every finite set of places and of stores, every conversion `c`, every
scale `σ`, every contents' velocity below `C`. In CE-L3: any finite number of bodies before and
after, any fixed numbers, any velocities below `C`, every relative velocity below `C`, every
direction, every unit of momentum `χ ≠ 0` (`χ = κ = 1/C²` is the target's, U-MOM). No hypothesis
names a body, a centre, a number of bodies, a chosen clock, a power or a region named by `L`;
there is no difference between inside and outside `L`. The numbers in the statements are numbers
the mathematics produces (the 1 of a clock rate equal to A's, the 3 of `K − 3`, which the two
balances produce as a double zero at `V = 0`). Every statement is exact.

## Premises, with their labels

* `S : Setting` (C > 0, 𝓜 > 0, 𝓜 the complete amount, A3.1): DEFINITION.
* The clock step `∇f = g/C²` at the places of a path: DERIVED from A3.1 and A3.2
  (`clockStep_from_conservation`, `clockStep_from_closed_total`, `Proofs\General\Clock.lean`); here
  turned into the balance of the probe by CS-1 for every space (`balance_iff_clockStep_anySpace`)
  and integrated along the path: legs L1 and L3.
* The light's entry `f·E`, the same along its path (L4, P6): DERIVED inside CE-L2 by T1
  (`free_amount_constant_from_conservation`) from its hypotheses for the light: A3.1, the complete
  amount the same at every point of the light's path (DEFINITION), and A3.2 with the class, its
  derivative in the light's share at zero is the light's own energy times `f` (DEFINITION; the
  class: every part of the arrangement still, P6; the words at every moment: STUB-AT-ONCE).
* The readings of each leg (the holders' work per step, the store's top-up): DERIVED (the clock
  step; A3.1). The conversion of each reading: `f` for the variable (A3.2, DEFINITION); `σ` or `c`
  for the object tested (comparison side, in the conclusion only).
* (iii): the energy factor `e` of each store (A3.2 for stores on platforms; bridge C2, IMPORT
  reduced, for stores at rest with observers in motion); the energies left `E` (a closed cycle
  leaves energy only in stores, P7, DEFINITION); the light pattern's `e_a E_a = e_b E_b` (P6,
  DERIVED); the paths that join the places (the class; mathematics).
* (iv): `K = (γ_s − 1) μ_c C²`, the work a store gives to start the contents (special relativity
  at a place, IMPORT CS-P11, reduced); the holder holds `μ_w + γ_s μ_c` while the contents move
  (P14: DERIVED in PATHS_DERIVATION Step 3 (i), on that step's premise P7, special relativity at a
  place, IMPORT reduced), a hypothesis of the variable's conjunct; the
  holder holds `μ_w + μ_c` and the held number sets the holder's force by CLOCKSTEP Steps 3 and 6
  (P20: the object tested, in reading (A) of Lemma 0; comparison side; stated, not assumed), a
  hypothesis of the fixed number's conjunct. Without either, the first conjunct of (iv) gives the
  cycle for all held amounts `m_up`, `m_down`: `(f_b − f_a)(K − (m_up − m_down) C²)`.
* CE-L3: `κ = 1/C²` (C the unit of speed, registry 3.2); the velocities the moving observers read,
  `velIn` on a line (SR-L7's composition) and `boostVel` in every direction: SA-5, a theorem of
  the axioms page from A3; in the Lean, DEFINITION here, read as SA-5 through SR-1's anchors
  (special relativity at a place, IMPORT CS-P11, reduced by SR-L18 and SR-L19; HINT msg_609,
  O-MERGE OBSERVED); the fixed numbers' energy balance and momentum balance kept on `S` (A3.1 and
  A3.4 in S's units); `h i = E₀ i · γ(w i)`, the fixed numbers fixed in S's units (a hypothesis of
  (c) and of the variable's conjunct only; the energy `E₀ γ`: DERIVED in SR-1, `energy_function`).
* **A3-M with the fixed numbers** (each body's momentum is `χ h i` times its velocity as each
  observer reads it): UNTRACED, gap D-2. A hypothesis of the momentum conjuncts of CE-L3. In the
  statement it also stands over (c) and the variable's conjuncts, which use it only at `V = 0`, for
  `Σ h w = Σ h′ w′`; `ce_l3_without_A3M` states them without it.

General relativity: no statement of it is a premise, and none is used or compared.

## What the mathematics gives with A3-M and without it

* With it: (a), (b), (d) and (e): the momentum balance kept on `S` is kept by the observers moving
  at `V` exactly when nothing is exchanged, velocity by velocity; otherwise it fails at every speed
  of every separating direction but at most `K − 3`.
* Without it (CHECK-CE-I k2 (f)): the fixed numbers' energy balance has no `V` in it, so it is the
  same equation for every observer; and with each body's momentum held as one vector for every
  observer, the momentum balance has no `V` in it either: the last conjunct of CE-L3 states that it
  is then kept for every `V`. No failure of the balance follows. The energies (c) do not need A3-M:
  each side's energies need no momentum hypothesis; 'before and after alike' and the variable's two
  balances need only `Σ h w = Σ h′ w′`, the bodies' momentum balance on `S`; and, with the energy
  balance, 'alike' holds at a nonzero relative velocity on a line, or at every relative velocity in
  every direction, exactly when `Σ h w = Σ h′ w′` (`ce_l3_without_A3M`).

## Which of Einstein's objects (1), (2), (3) each tests

* Each tests object (2), the one fixed number. CE-L2 tests it in either reading of Lemma 0: held as
  the amount, every reading is converted at one scale and a closed cycle creates energy ((ii)); any
  conversion of the place closes every cycle only as a constant times `f`, the variable ((iii));
  kept with the conversion by `f` (reading (A)), the number is not the amount where `f` differs
  (`conservedOn_fixed_iff`, Document 1), and where it sets the holder's force a closed cycle creates
  energy too ((iv)). CE-L3 tests one fixed number used as the energy of each of N bodies by
  observers in relative motion.
* Neither tests object (1), the zero covariant divergence: it passes for every metric
  (`gr_test_passes_every_metric`).
* Neither tests object (3), a solution of Einstein's equations: every leg of the class of cycles
  closes in the variable's account for every clock rate `f` ((0)), and observers in relative motion
  keep every balance with the energy factor (the variable's conjuncts of CE-L3).

## What this module does not show

* Arrangements that change in time (circumstance (ii); STUB-AT-ONCE, Document 5): the cycles here
  are in a still arrangement.
* Exchanges between bodies at places of different clock rate and in relative motion together; the
  box of (iv) is the combination carried here.
* Theorem CE-I-C (ii), leg by leg along a path (the energy created on a lowering is `μC²` times the
  integral of `−f·d(c/f)`): a physics proof only (CE_I section 3.3), with no Lean target.
* Any statement about a solution of Einstein's equations.
-/

open Filter Topology Polynomial

namespace Proofs.General.CircumstancesCounterexamples

open Proofs.KnownFalse.HiddenStaticConstant
open Proofs.General.Clock
open Proofs.General.Motion
open Proofs.General.Scale
open Proofs.SR.FromConservation

/-! ## 1. CE-L2: the cycles through places of different clock rate -/

/-- **Step of CE-L2 (iii), Theorem CE-I-C (i): every conversion closes every cycle exactly when it
is a constant times the energy factor.** For every index type `ι` of stores, every finite set `s`
of stores, every energy factor `e` with `e k ≠ 0` on `s` and every conversion `c`: every pattern of
energies `En` left in the stores of `s` with `Σ e·En = 0` has `Σ c·En = 0` exactly when `c/e` is
the same for every store of `s`; and for every stores `a ≠ b` of `s` and every `Eb`, `Ea` with
`e a · Ea = e b · Eb`, the pattern of light sent from `b` to `a` (`Ea` at `a`, `−Eb` at `b`, zero
elsewhere) has `Σ e·En = 0` and `Σ c·En = Eb · e b · (c a/e a − c b/e b)`.

Class: every index of stores, every finite set, every energy factor, every conversion; no store is
named, and the pair `a`, `b` is the one that the negation of the sameness of `c/e` on `s` provides
(the number of the transitive argument). Labels: `Σ e·En = 0` is Step 1, A3.1 with A3.2
(DEFINITION), as the hypothesis of each pattern; `e a · Ea = e b · Eb` is P6 (DERIVED); `c` is
the object tested. Mathematics: linear algebra. -/
theorem cycles_close_iff_ratio_const {ι : Type*} (s : Finset ι) (e c : ι → ℝ)
    (he : ∀ i ∈ s, e i ≠ 0) :
    ((∀ En : ι → ℝ, ∑ i ∈ s, e i * En i = 0 → ∑ i ∈ s, c i * En i = 0) ↔
      ∀ i ∈ s, ∀ l ∈ s, c i / e i = c l / e l) ∧
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ Eb Ea : ℝ, e a * Ea = e b * Eb →
      ∃ En : ι → ℝ, En a = Ea ∧ En b = -Eb ∧ (∀ i, i ≠ a → i ≠ b → En i = 0) ∧
        ∑ i ∈ s, e i * En i = 0 ∧
        ∑ i ∈ s, c i * En i = Eb * e b * (c a / e a - c b / e b)) := by
  classical
  -- the pattern of light sent from `b` to `a`
  have hpat : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ Eb Ea : ℝ, e a * Ea = e b * Eb →
      ∃ En : ι → ℝ, En a = Ea ∧ En b = -Eb ∧ (∀ i, i ≠ a → i ≠ b → En i = 0) ∧
        ∑ i ∈ s, e i * En i = 0 ∧
        ∑ i ∈ s, c i * En i = Eb * e b * (c a / e a - c b / e b) := by
    intro a ha b hb hab Eb Ea hE
    refine ⟨fun k => (Pi.single a Ea : ι → ℝ) k + (Pi.single b (-Eb) : ι → ℝ) k, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hab]
    · simp [Ne.symm hab]
    · intro k hka hkb
      simp [hka, hkb]
    · simp only [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single_of_mem a ha, Finset.sum_eq_single_of_mem b hb]
      · simp only [Pi.single_eq_same]
        linarith
      · intro k _ hk
        simp [hk]
      · intro k _ hk
        simp [hk]
    · simp only [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single_of_mem a ha, Finset.sum_eq_single_of_mem b hb]
      · simp only [Pi.single_eq_same]
        have hea := he a ha
        have heb := he b hb
        have hEa : Ea = e b * Eb / e a := by
          field_simp
          linarith
        rw [hEa]
        field_simp
        ring
      · intro k _ hk
        simp [hk]
      · intro k _ hk
        simp [hk]
  refine ⟨⟨fun h k hk l hl => ?_, fun h En hEn => ?_⟩, hpat⟩
  · by_cases hkl : k = l
    · rw [hkl]
    obtain ⟨En, -, -, -, h0, h1⟩ := hpat k hk l hl hkl 1 (e l / e k)
      (by field_simp [he k hk])
    have h2 := h En h0
    rw [h1] at h2
    have hel := he l hl
    have : c k / e k - c l / e l = 0 := by
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · norm_num at h4
        · exact absurd h4 hel
      · exact h3
    linarith
  · by_cases hs : s.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hs
      have hc : ∀ k ∈ s, c k = (c k₀ / e k₀) * e k := by
        intro k hk
        rw [h k₀ hk₀ k hk]
        field_simp [he k hk]
      rw [Finset.sum_congr rfl (fun k hk => by rw [hc k hk, mul_assoc]), ← Finset.mul_sum, hEn,
        mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

/-- **Step of CE-L2 (ii): the sign of the cycle's return** (CE_I Step 5). For every real `y`,
`g(y) = y − 1 + e^(−y)` is positive for `y ≠ 0` and zero at `y = 0`. Mathematics:
`Real.add_one_lt_exp` at `−y`. -/
theorem cycle_return_sign (y : ℝ) :
    (y ≠ 0 → 0 < y - 1 + Real.exp (-y)) ∧ (y = 0 → y - 1 + Real.exp (-y) = 0) := by
  refine ⟨fun hy => ?_, fun hy => by subst hy; simp⟩
  have := Real.add_one_lt_exp (neg_ne_zero.mpr hy)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The probe-and-light cycle between the ends of a path, in the account that converts each
reading by `c`** (CE_I section 3.3, Step 4, and section 3.4). The path `x` runs from the place
`a = x a` to the place `b = x b`; along it the integrand of f · dr is `g(x′)/(C² f)`, and the
energy delivered to the outside is added up, leg by leg, each reading converted by `c` at the place
where it is read:

* L1: the probe of rest energy `μC²` is lowered from `b` to `a`; each holder on the way reads the
  work `μC² · g(x′)/(C² f)` per step (the clock step);
* L2: at `a` the probe sends light of own energy `ε`; nothing is delivered;
* L3: the probe, rest energy `μC² − ε`, is raised from `a` to `b`; each holder gives
  `(μC² − ε) · g(x′)/(C² f)` per step;
* L4: the light climbs to `b` and the probe takes it in with own energy `Eb`; nothing is delivered;
* L5: a store at `b` tops the probe up to its rest energy: it gives `ε − Eb`.

A definition. With `c = f` it is the variable's account (A3.2); with `c` a constant `σ` it is the
account of the one fixed number (Lemma 0); every other `c` is the object tested in (iii). -/
noncomputable def probeLightCycle (C : ℝ) (c f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (a b μ ε Eb : ℝ) : ℝ :=
  (∫ s in a..b, c (x s) * (μ * C ^ 2 * (g (x s) (x' s) / (C ^ 2 * f (x s))))) + 0 -
    (∫ s in a..b, c (x s) * ((μ * C ^ 2 - ε) * (g (x s) (x' s) / (C ^ 2 * f (x s))))) + 0 -
    c (x b) * (ε - Eb)

/-- **The box cycle held on platforms, in A's units** (CE_I M4 and section 4.4). The path `x` runs
from `a = x a` to `b = x b`. Legs: a store at `a` starts the box's contents moving and gives `K`
(entered `−f_a K`); the holders raise the box from `a` to `b` holding `mUp` (each gives
`mUp C² · g(x′)/(C² f)` per step, converted by `f`); a store at `b` stops the contents and takes
`K` (`+f_b K`); the holders lower the box, contents at rest, holding `mDown`. A definition; every
reading is converted by the clock rate at its place (reading (A) of Lemma 0); what the holder holds
is the object tested. -/
noncomputable def boxCycle (C : ℝ) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E)
    (a b K mUp mDown : ℝ) : ℝ :=
  -(f (x a) * K) -
    (∫ s in a..b, f (x s) * (mUp * C ^ 2 * (g (x s) (x' s) / (C ^ 2 * f (x s))))) +
    f (x b) * K +
    (∫ s in a..b, f (x s) * (mDown * C ^ 2 * (g (x s) (x' s) / (C ^ 2 * f (x s)))))

/-- **Step of CE-L2: the legs along a path** (CE_I Step 4, L1 and L3). For every real
inner-product space of places, every `C ≠ 0`, every clock rate `f`, and every path `x` from `x a` to
`x b` with the clock step `∇f = g/C²` at its places, a positive clock rate there and a continuous
integrand:

* every rest energy `A` lowered along the path, its holders' readings converted by `f`, delivers
  `A f(x b) − A f(x a)`: the change of the probe's entry `A f`, which is the clock step's own
  balance (CS-1 for every space, `balance_iff_clockStep_anySpace`) integrated along the path;
* converted at one scale `σ`, the same readings deliver `σ A` times the integral of f · dr;
* the integral of f · dr along the path is `ln(f(x b)/f(x a))` (CS-2, `fdr_integral_eq_log_ratio`).

Class: every space, every clock rate, every path, every rest energy, every scale. Labels: the clock
step DERIVED (`clockStep_from_conservation`, `clockStep_from_closed_total`); the path's derivative,
the positivity and the continuity: mathematics. -/
theorem cycle_legs_along_path (C : ℝ) (hC : C ≠ 0) (f : E → ℝ) (g : E → E →L[ℝ] ℝ)
    (x x' : ℝ → E) (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / C ^ 2) • g (x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (x s))
    (hk : ContinuousOn (fun s => g (x s) (x' s) / (C ^ 2 * f (x s))) (Set.uIcc a b)) :
    (∀ A : ℝ, ∫ s in a..b, f (x s) * (A * (g (x s) (x' s) / (C ^ 2 * f (x s)))) =
      A * f (x b) - A * f (x a)) ∧
    (∀ σ A : ℝ, ∫ s in a..b, σ * (A * (g (x s) (x' s) / (C ^ 2 * f (x s)))) =
      σ * A * fdrIntegral C f g x x' a b) ∧
    fdrIntegral C f g x x' a b = Real.log (f (x b) / f (x a)) := by
  have hC2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have hfx : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun s => f (x s)) (g (x s) (x' s) / C ^ 2) s := by
    intro s hs
    have h := (hstep s hs).comp_hasDerivAt s (hx s hs)
    rw [smul_apply, smul_eq_mul] at h
    exact h.congr_deriv (by ring)
  refine ⟨fun A => ?_, fun σ A => ?_, ?_⟩
  · by_cases hA : A = 0
    · subst hA; simp
    have hm : A / C ^ 2 ≠ 0 := div_ne_zero hA hC2
    -- the balance of a probe of rest energy `A` (CS-1 for every space,
    -- `balance_iff_clockStep_anySpace`), along the path
    have hbal : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun s => A / C ^ 2 * C ^ 2 * f (x s))
        (A / C ^ 2 * g (x s) (x' s)) s := by
      intro s hs
      have hfs : f (x s) ≠ 0 := (hpos s hs).ne'
      let w : ℝ × E → E →L[ℝ] ℝ := fun p => (f p.2)⁻¹ • g p.2
      have hgw : f (x s) • w (0, x s) = g (x s) := by
        simp only [w, smul_smul, mul_inv_cancel₀ hfs, one_smul]
      have hst : HasFDerivAt (fun y => (fun p : ℝ × E => f p.2) ((0 : ℝ), y))
          ((1 / C ^ 2) • ((fun p : ℝ × E => f p.2) ((0 : ℝ), x s) • w (0, x s))) (x s) := by
        simp only
        rw [hgw]
        exact hstep s hs
      have hb := (balance_iff_clockStep_anySpace C hC (fun p : ℝ × E => f p.2) w (A / C ^ 2) hm
        ((0 : ℝ), x s)).2 hst
      have h := hb.comp_hasDerivAt s (hx s hs)
      simp only at h
      refine h.congr_deriv ?_
      simp only [w, smul_apply, smul_eq_mul]
      field_simp
    have hint : Set.EqOn (fun s => f (x s) * (A * (g (x s) (x' s) / (C ^ 2 * f (x s)))))
        (fun s => A / C ^ 2 * g (x s) (x' s)) (Set.uIcc a b) := by
      intro s hs
      have hfs : f (x s) ≠ 0 := (hpos s hs).ne'
      simp only
      field_simp
    have hcont : ContinuousOn (fun s => f (x s)) (Set.uIcc a b) :=
      fun s hs => (hfx s hs).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn
        (fun s => f (x s) * (A * (g (x s) (x' s) / (C ^ 2 * f (x s))))) (Set.uIcc a b) :=
      hcont.mul (continuousOn_const.mul hk)
    rw [intervalIntegral.integral_congr hint]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hbal
      ((hcont2.congr hint.symm).intervalIntegrable)]
    field_simp
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    unfold fdrIntegral
    ring
  · exact fdr_integral_eq_log_ratio C (fun p : ℝ × E => f p.2) (fun p : ℝ × E => g p.2) 0 x x'
      a b hx (fun s hs => hstep s hs) hpos hk

/-- **CE-L2. Held as the amount, the one fixed number runs a machine that creates energy wherever
the integral of f · dr is not zero; the variable 𝓜/f runs none** (CE_I Lemma 0, Theorem CE-I-F,
Theorem CE-I-C (i), M3, M4; its section 5).

The author (3 December 2026, msg_1246): "Then, provide a worked example of a counter example for each situation above that shows how Einstiens field equations would break conservation laws."

The author (3 December 2026, msg_1189): "The counter example has to be a general case. But, you can add an none load bearing illustrative, toy examples and toy calculation of a simple counter example that illustrated the generatic counter-example."

For every real inner-product space `E` of places, every setting `S`, every clock rate `f` of the
place (a still arrangement) and every index type `ι` of stores or observers:

* **(0) The variable.** For every path `x` from the place `a = x a` to the place `b = x b` with the
  clock step at its places, a positive clock rate there and a continuous integrand, every probe
  (rest energy `μC²`) and every light that leaves `a` with own energy `ε` and runs along any path
  `z` to `b`, arriving with own energy `Eb`, the complete amount along the light's path being the
  same at every point (A3.1) and its derivative in the light's share at zero the light's own
  energy times `f` (A3.2 with the class): `f_b Eb = f_a ε` (L4, T1 for the light); each leg read
  in A's units by the clock rate at its place delivers L1 `μC² f_b − μC² f_a`, L3
  `−(μC² − ε)(f_b − f_a)`, L5 `−ε(f_b − f_a)`, and L2, L4 nothing; the five legs add to zero.
* **(ii) One scale.** For the same cycle: the integral of f · dr from `a` to `b` is
  `y = ln(f_b/f_a)` and `e^(−y) = f_a/f_b`; with every reading converted at one scale `σ`, L1
  delivers `σμC² y`, L3 `−σ(μC² − ε) y`, L5 `−σε(1 − e^(−y))`, and the cycle returns
  `σε(y − 1 + e^(−y))`; for `σ > 0` and `ε > 0` it is positive exactly when `y ≠ 0`, exactly when
  `f_a ≠ f_b`; for `σ ≠ 0` and `ε ≠ 0` it is zero exactly when `y` is zero. The probe's rest
  amount drops out. For every `σ` and `ε`, the return has the sign of `σε` exactly when `y ≠ 0`
  (`cycle_sign_every`); so with `σ > 0` and `ε < 0` it is negative exactly when `y ≠ 0`. Run
  backwards (every leg reversed, the light sent from `b` down to `a`), the cycle returns the
  negative of the forward account, which is the value at `−ε` (CE_I Step 5): it destroys energy in
  that account.
* **(i) Lemma 0.** For every conversion `c` of the observers' readings, every number `N` and every
  set `D` of observers: if `c · N = 𝓜` on `D` then `c = 𝓜/N` on `D` (one scale for every member);
  with `N ≠ 0` the two are equivalent; with `N = 𝓜` the scale is 1, with `N = 𝓜/f_p` it is `f_p`.
* **(iii) Every conversion** (Theorem CE-I-C (i)). For every finite set `s` of stores, every energy
  factor `e ≠ 0` on `s` and every conversion `c`: every pattern of energies left with `Σ e·E = 0`
  has `Σ c·E = 0` exactly when `c/e` is the same on `s`; the light sent between stores realizes the
  failure. The statement is about patterns: a closed cycle leaves a pattern with `Σ e·E = 0`
  (A3.1 with A3.2, CE_I Step 1), and the light sent between two stores is a closed cycle that
  leaves the pattern of the second conjunct; so a conversion closes every closed cycle exactly when
  `c/e` is the same on `s`, the 'only if' through the light cycles alone (`light_cycles_suffice`).
  With `e = γ f` for stores at rest with observers in motion this is M3. With the places'
  clock rate `f > 0` on a finite set of places and one scale `σ ≠ 0`: every pattern with
  `Σ f·E = 0` has `Σ σ·E = 0` exactly when `f` is the same at all the places; and, for every family
  of paths that joins them with the clock step, exactly when the integral of f · dr is zero between
  any of them. Joined with
  Lemma 0, for every `c` and every `N ≠ 0`: a conversion closes every pattern with `Σ f·E = 0` and
  holds `N` as the amount on the set exactly when `f` is the same at all its places and
  `c = 𝓜/N` there; so an entry added beside the fixed number closes the cycles only by making the
  total entry a constant times `f`, the variable, and then the fixed number is the amount only where
  the clock rates agree.
* **(iv) The box cycle** (M4). For every path as in (0), every walls' and contents' rest amounts
  `μ_w`, `μ_c`, every contents' velocity `u` below `C` relative to the holder with
  `K = (γ(u) − 1) μ_c C²`, and all held amounts `m_up`, `m_down`: the cycle is
  `(f_b − f_a)(K − (m_up − m_down) C²)`; with P14 (`m_up = μ_w + γ μ_c`, `m_down = μ_w + μ_c`) it
  is 0; with P20 (`m_up = m_down = μ_w + μ_c`) it is `μ_c C² (γ − 1)(f_b − f_a)
  = μ_c C² f_a (e^(ln γ) − 1)(e^(I_p) − 1)`, `I_p` the integral of f · dr from `a` to `b`, and it
  is zero exactly when `μ_c` is zero, or `u = 0`, or `f_a = f_b`.

Class: every space of places, every clock rate of a still arrangement (N bodies of arbitrary shape;
none is named), every path, every probe, every light, every finite set of places and of stores,
every conversion, every scale, every index type. No hypothesis names a body, a centre, a number of
bodies, a chosen clock, a power or a region named by `L`;
there is no difference between inside and outside `L`. GENERAL under G3. Every statement is exact.

Labels: `S` DEFINITION; the clock step DERIVED (`clockStep_from_conservation`,
`clockStep_from_closed_total`); the light's hypotheses, A3.1 and A3.2 with the class (DEFINITION;
P6; STUB-AT-ONCE for the words at every moment), from which L4 is DERIVED here by T1; the path's
derivative, the positivity, the continuity and the light's path: mathematics; `σ`, `c`, `N` and
what the holder holds: the object tested (comparison side), quantified and never assumed; the
energy factors `e`: A3.2, and bridge C2 (IMPORT, reduced) for stores in motion; in (iii) the paths
that join the places: the class; in (iv) `K` special relativity at a place (IMPORT CS-P11,
reduced), P14 DERIVED (PATHS_DERIVATION Step 3 (i), on its premise P7, IMPORT reduced), P20 the
object tested in reading (A),
comparison side. -/
theorem constant_runs_a_machine_that_creates_energy {ι : Type*} (S : Setting) (f : E → ℝ) :
    -- (0) and (ii): the probe-and-light cycle between the ends of every path with the clock step
    (∀ (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / S.c ^ 2) • g (x s)) (x s)) →
      (∀ s ∈ Set.uIcc a b, 0 < f (x s)) →
      ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (x s))) (Set.uIcc a b) →
      ∀ (μ ε Eb : ℝ) (z : ℝ → E) (Eℓ : ℝ → ℝ) (Mℓ : ℝ → ℝ → ℝ) (I : Set ℝ) (t₀ t₁ : ℝ),
      t₀ ∈ I → t₁ ∈ I → z t₀ = x a → z t₁ = x b → Eℓ t₀ = ε → Eℓ t₁ = Eb →
      (∀ t ∈ I, ∀ q : ℝ, Mℓ t q = Mℓ t₀ q) →
      (∀ t ∈ I, HasDerivAt (Mℓ t) (Eℓ t * f (z t)) 0) →
      -- (0) the variable
      (f (x b) * Eb = f (x a) * ε ∧
        (∫ s in a..b, f (x s) * (μ * S.c ^ 2 * (g (x s) (x' s) / (S.c ^ 2 * f (x s))))) =
          μ * S.c ^ 2 * f (x b) - μ * S.c ^ 2 * f (x a) ∧
        -(∫ s in a..b, f (x s) * ((μ * S.c ^ 2 - ε) * (g (x s) (x' s) / (S.c ^ 2 * f (x s))))) =
          -((μ * S.c ^ 2 - ε) * (f (x b) - f (x a))) ∧
        -(f (x b) * (ε - Eb)) = -(ε * (f (x b) - f (x a))) ∧
        probeLightCycle S.c f f g x x' a b μ ε Eb = 0) ∧
      -- (ii) one scale
      (fdrIntegral S.c f g x x' a b = Real.log (f (x b) / f (x a)) ∧
        Real.exp (-fdrIntegral S.c f g x x' a b) = f (x a) / f (x b) ∧
        (∀ σ : ℝ,
          (∫ s in a..b, σ * (μ * S.c ^ 2 * (g (x s) (x' s) / (S.c ^ 2 * f (x s))))) =
            σ * μ * S.c ^ 2 * fdrIntegral S.c f g x x' a b ∧
          -(∫ s in a..b, σ * ((μ * S.c ^ 2 - ε) * (g (x s) (x' s) / (S.c ^ 2 * f (x s))))) =
            -(σ * (μ * S.c ^ 2 - ε) * fdrIntegral S.c f g x x' a b) ∧
          -(σ * (ε - Eb)) = -(σ * ε * (1 - Real.exp (-fdrIntegral S.c f g x x' a b))) ∧
          probeLightCycle S.c (fun _ => σ) f g x x' a b μ ε Eb =
            σ * ε * (fdrIntegral S.c f g x x' a b - 1 +
              Real.exp (-fdrIntegral S.c f g x x' a b))) ∧
        (∀ σ : ℝ, 0 < σ → 0 < ε →
          (0 < probeLightCycle S.c (fun _ => σ) f g x x' a b μ ε Eb ↔
            fdrIntegral S.c f g x x' a b ≠ 0) ∧
          (0 < probeLightCycle S.c (fun _ => σ) f g x x' a b μ ε Eb ↔ f (x a) ≠ f (x b))) ∧
        (∀ σ : ℝ, σ ≠ 0 → ε ≠ 0 →
          (probeLightCycle S.c (fun _ => σ) f g x x' a b μ ε Eb = 0 ↔
            fdrIntegral S.c f g x x' a b = 0)))) ∧
    -- (i) Lemma 0
    (∀ (c : ι → ℝ) (N : ℝ) (D : Set ι),
        ((∀ y ∈ D, c y * N = S.M) → ∀ y ∈ D, c y = S.M / N) ∧
        (N ≠ 0 → ((∀ y ∈ D, c y * N = S.M) ↔ ∀ y ∈ D, c y = S.M / N)) ∧
        ((∀ y ∈ D, c y * N = S.M) → ∀ y ∈ D, ∀ y' ∈ D, c y = c y') ∧
        ((∀ y ∈ D, c y * S.M = S.M) ↔ ∀ y ∈ D, c y = 1) ∧
        (∀ fp : ℝ, 0 < fp → ((∀ y ∈ D, c y * (S.M / fp) = S.M) ↔ ∀ y ∈ D, c y = fp))) ∧
    -- (iii) every conversion, every energy factor, every finite set of stores
    (∀ (s : Finset ι) (e c : ι → ℝ), (∀ i ∈ s, e i ≠ 0) →
      ((∀ En : ι → ℝ, ∑ i ∈ s, e i * En i = 0 → ∑ i ∈ s, c i * En i = 0) ↔
        ∀ i ∈ s, ∀ l ∈ s, c i / e i = c l / e l) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ Eb Ea : ℝ, e a * Ea = e b * Eb →
        ∃ En : ι → ℝ, En a = Ea ∧ En b = -Eb ∧ (∀ i, i ≠ a → i ≠ b → En i = 0) ∧
          ∑ i ∈ s, e i * En i = 0 ∧
          ∑ i ∈ s, c i * En i = Eb * e b * (c a / e a - c b / e b))) ∧
    -- (iii) with the clock rate of the places: one scale, and the integral of f · dr
    (∀ (s : Finset E) (σ : ℝ), (∀ p ∈ s, 0 < f p) → σ ≠ 0 →
      ((∀ En : E → ℝ, ∑ p ∈ s, f p * En p = 0 → ∑ p ∈ s, σ * En p = 0) ↔
        ∀ p ∈ s, ∀ q ∈ s, f p = f q) ∧
      ∀ (g : E → E →L[ℝ] ℝ) (γ γ' : E → E → ℝ → E) (a₀ b₀ : E → E → ℝ),
        (∀ p ∈ s, ∀ q ∈ s, γ p q (a₀ p q) = p ∧ γ p q (b₀ p q) = q ∧
          (∀ t ∈ Set.uIcc (a₀ p q) (b₀ p q), HasDerivAt (γ p q) (γ' p q t) t) ∧
          (∀ t ∈ Set.uIcc (a₀ p q) (b₀ p q),
            HasFDerivAt f ((1 / S.c ^ 2) • g (γ p q t)) (γ p q t)) ∧
          (∀ t ∈ Set.uIcc (a₀ p q) (b₀ p q), 0 < f (γ p q t)) ∧
          ContinuousOn (fun t => g (γ p q t) (γ' p q t) / (S.c ^ 2 * f (γ p q t)))
            (Set.uIcc (a₀ p q) (b₀ p q))) →
        ((∀ p ∈ s, ∀ q ∈ s, f p = f q) ↔
          ∀ p ∈ s, ∀ q ∈ s, fdrIntegral S.c f g (γ p q) (γ' p q) (a₀ p q) (b₀ p q) = 0)) ∧
    -- (iii) joined with Lemma 0: closing every pattern with Σ f·E = 0 and being the amount,
    -- together
    (∀ (s : Finset E) (c : E → ℝ) (N : ℝ), (∀ p ∈ s, 0 < f p) → N ≠ 0 →
      (((∀ En : E → ℝ, ∑ p ∈ s, f p * En p = 0 → ∑ p ∈ s, c p * En p = 0) ∧
          ∀ p ∈ s, c p * N = S.M) ↔
        (∀ p ∈ s, ∀ q ∈ s, f p = f q) ∧ ∀ p ∈ s, c p = S.M / N)) ∧
    -- (iv) the box held on a platform whose contents move
    (∀ (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ),
      (∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s) →
      (∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / S.c ^ 2) • g (x s)) (x s)) →
      (∀ s ∈ Set.uIcc a b, 0 < f (x s)) →
      ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (x s))) (Set.uIcc a b) →
      ∀ (μw μc K mUp mDown : ℝ) (u : E), ‖u‖ ^ 2 < S.c ^ 2 →
      K = (energyFactor S.c u - 1) * μc * S.c ^ 2 →
      boxCycle S.c f g x x' a b K mUp mDown =
          (f (x b) - f (x a)) * (K - (mUp - mDown) * S.c ^ 2) ∧
      (mUp = μw + energyFactor S.c u * μc → mDown = μw + μc →
        boxCycle S.c f g x x' a b K mUp mDown = 0) ∧
      (mUp = μw + μc → mDown = μw + μc →
        boxCycle S.c f g x x' a b K mUp mDown =
          μc * S.c ^ 2 * (energyFactor S.c u - 1) * (f (x b) - f (x a)) ∧
        boxCycle S.c f g x x' a b K mUp mDown =
          μc * S.c ^ 2 * f (x a) * (Real.exp (Real.log (energyFactor S.c u)) - 1) *
            (Real.exp (fdrIntegral S.c f g x x' a b) - 1) ∧
        (boxCycle S.c f g x x' a b K mUp mDown = 0 ↔ μc = 0 ∨ u = 0 ∨ f (x a) = f (x b)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (0) and (ii)
  · intro g x x' a b hx hstep hpos hk μ ε Eb z Eℓ Mℓ I t₀ t₁ ht₀ ht₁ hz₀ hz₁ hε hEb hcons hentry
    have hC : S.c ≠ 0 := S.hc.ne'
    obtain ⟨hL, hLσ, hlog⟩ := cycle_legs_along_path S.c hC f g x x' a b hx hstep hpos hk
    have hfa := hpos a Set.left_mem_uIcc
    have hfb := hpos b Set.right_mem_uIcc
    -- L4: the light's entry `f · E` is the same along its path (T1 for the light)
    have hL4 : f (x b) * Eb = f (x a) * ε := by
      have h := (free_amount_constant_from_conservation S.c f g z (fun _ => 0) Eℓ Mℓ I t₀ ht₀
        hcons hentry).1 t₁ ht₁
      rw [hz₀, hz₁, hε, hEb] at h
      linarith
    set y := fdrIntegral S.c f g x x' a b with hy
    have hexp : Real.exp (-y) = f (x a) / f (x b) := by
      rw [hlog, Real.exp_neg, Real.exp_log (div_pos hfb hfa), inv_div]
    have hEbv : Eb = ε * (f (x a) / f (x b)) := by
      field_simp
      linarith
    have hcyc : ∀ σ : ℝ, probeLightCycle S.c (fun _ => σ) f g x x' a b μ ε Eb =
        σ * ε * (y - 1 + Real.exp (-y)) := by
      intro σ
      unfold probeLightCycle
      rw [hLσ σ, hLσ σ, hexp, hEbv]
      ring
    have hy0 : y = 0 ↔ f (x a) = f (x b) := by
      rw [hlog]
      constructor
      · intro h
        have h1 := Real.eq_one_of_pos_of_log_eq_zero (div_pos hfb hfa) h
        exact ((div_eq_one_iff_eq hfa.ne').mp h1).symm
      · intro h
        rw [h, div_self hfb.ne', Real.log_one]
    have hg := cycle_return_sign y
    have hpos' : ∀ σ : ℝ, 0 < σ → 0 < ε →
        (0 < probeLightCycle S.c (fun _ => σ) f g x x' a b μ ε Eb ↔ y ≠ 0) := by
      intro σ hσ hε0
      rw [hcyc σ]
      constructor
      · intro h h0
        rw [hg.2 h0, mul_zero] at h
        exact lt_irrefl 0 h
      · intro h0
        exact mul_pos (mul_pos hσ hε0) (hg.1 h0)
    refine ⟨⟨hL4, hL (μ * S.c ^ 2), by rw [hL]; ring, by linear_combination hL4, ?_⟩, hlog, hexp,
      fun σ => ⟨(hLσ σ (μ * S.c ^ 2)).trans (by ring), by rw [hLσ σ (μ * S.c ^ 2 - ε)],
        by rw [hexp, hEbv]; ring, hcyc σ⟩,
      fun σ hσ hε0 => ⟨hpos' σ hσ hε0, (hpos' σ hσ hε0).trans (not_congr hy0)⟩, ?_⟩
    · unfold probeLightCycle
      rw [hL, hL]
      linear_combination hL4
    · intro σ hσ hε0
      rw [hcyc σ]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h1 | h1
        · rcases mul_eq_zero.mp h1 with h2 | h2
          · exact absurd h2 hσ
          · exact absurd h2 hε0
        · by_contra hne
          have := hg.1 hne
          linarith
      · intro h
        rw [hg.2 h, mul_zero]
  -- (i)
  · intro c N D
    have hM : S.M ≠ 0 := S.hM.ne'
    have fwd : ∀ N : ℝ, (∀ y ∈ D, c y * N = S.M) → ∀ y ∈ D, c y = S.M / N := by
      intro N h y hy
      have hN : N ≠ 0 := by
        rintro rfl
        have := h y hy
        rw [mul_zero] at this
        exact hM this.symm
      rw [eq_div_iff hN]
      exact h y hy
    have hiff : ∀ N : ℝ, N ≠ 0 → ((∀ y ∈ D, c y * N = S.M) ↔ ∀ y ∈ D, c y = S.M / N) := by
      intro N hN
      refine ⟨fwd N, fun h y hy => ?_⟩
      rw [h y hy, div_mul_cancel₀ _ hN]
    refine ⟨fwd N, hiff N, fun h y hy y' hy' => by rw [fwd N h y hy, fwd N h y' hy'], ?_, ?_⟩
    · rw [hiff S.M hM]
      simp only [div_self hM]
    · intro fp hfp
      rw [hiff (S.M / fp) (div_ne_zero hM hfp.ne')]
      have e : S.M / (S.M / fp) = fp := by field_simp
      simp only [e]
  -- (iii), every conversion
  · intro s e c he
    exact cycles_close_iff_ratio_const s e c he
  -- (iii) with the places
  · intro s σ hf hσ
    refine ⟨?_, ?_⟩
    · rw [(cycles_close_iff_ratio_const s f (fun _ => σ) (fun p hp => (hf p hp).ne')).1]
      refine ⟨fun h p hp q hq => ?_, fun h p hp q hq => by rw [h p hp q hq]⟩
      have e := h p hp q hq
      have hp' := (hf p hp).ne'
      have hq' := (hf q hq).ne'
      field_simp at e
      linarith
    · intro g γ γ' a₀ b₀ hpath
      have hC : S.c ≠ 0 := S.hc.ne'
      have hlog : ∀ p ∈ s, ∀ q ∈ s,
          fdrIntegral S.c f g (γ p q) (γ' p q) (a₀ p q) (b₀ p q) = Real.log (f q / f p) := by
        intro p hp q hq
        obtain ⟨h0, h1, hx, hst, hpos, hk⟩ := hpath p hp q hq
        have h := (cycle_legs_along_path S.c hC f g (γ p q) (γ' p q) (a₀ p q) (b₀ p q) hx hst hpos
          hk).2.2
        rw [h, h0, h1]
      constructor
      · intro h p hp q hq
        rw [hlog p hp q hq, h p hp q hq, div_self (hf q hq).ne', Real.log_one]
      · intro h p hp q hq
        have e := h p hp q hq
        rw [hlog p hp q hq] at e
        have h1 := Real.eq_one_of_pos_of_log_eq_zero (div_pos (hf q hq) (hf p hp)) e
        exact ((div_eq_one_iff_eq (hf p hp).ne').mp h1).symm
  -- (iii) joined
  · intro s c N hf hN
    have hM : S.M ≠ 0 := S.hM.ne'
    have hMN : S.M / N ≠ 0 := div_ne_zero hM hN
    rw [(cycles_close_iff_ratio_const s f c (fun p hp => (hf p hp).ne')).1]
    have hamt : (∀ p ∈ s, c p * N = S.M) ↔ ∀ p ∈ s, c p = S.M / N :=
      ⟨fun h p hp => by rw [eq_div_iff hN]; exact h p hp,
          fun h p hp => by rw [h p hp, div_mul_cancel₀ _ hN]⟩
    rw [hamt]
    constructor
    · rintro ⟨hr, hc⟩
      refine ⟨fun p hp q hq => ?_, hc⟩
      have e := hr p hp q hq
      rw [hc p hp, hc q hq] at e
      have hp' := (hf p hp).ne'
      have hq' := (hf q hq).ne'
      field_simp at e
      linarith
    · rintro ⟨hfc, hc⟩
      exact ⟨fun p hp q hq => by rw [hc p hp, hc q hq, hfc p hp q hq], hc⟩
  -- (iv)
  · intro g x x' a b hx hstep hpos hk μw μc K mUp mDown u hu hK
    have hC : S.c ≠ 0 := S.hc.ne'
    obtain ⟨hL, -, hlog⟩ := cycle_legs_along_path S.c hC f g x x' a b hx hstep hpos hk
    have hfa := hpos a Set.left_mem_uIcc
    have hfb := hpos b Set.right_mem_uIcc
    have hγpos : 0 < energyFactor S.c u := (energyFactor_facts hC u hu).2.1
    have hγ1 : energyFactor S.c u = 1 ↔ u = 0 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h0, -⟩ :=
        moving_observer_reads S 1 S.M one_pos (by ring) u hu
      rw [h0, div_eq_one_iff_eq hγpos.ne']
      exact eq_comm
    have hgen : boxCycle S.c f g x x' a b K mUp mDown =
        (f (x b) - f (x a)) * (K - (mUp - mDown) * S.c ^ 2) := by
      unfold boxCycle
      have e1 := hL (mUp * S.c ^ 2)
      have e2 := hL (mDown * S.c ^ 2)
      simp only [mul_assoc] at e1 e2 ⊢
      rw [e1, e2]
      ring
    refine ⟨hgen, fun hup hdown => ?_, fun hup hdown => ?_⟩
    · rw [hgen, hup, hdown, hK]
      ring
    · have hval : boxCycle S.c f g x x' a b K mUp mDown =
          μc * S.c ^ 2 * (energyFactor S.c u - 1) * (f (x b) - f (x a)) := by
        rw [hgen, hup, hdown, hK]
        ring
      refine ⟨hval, ?_, ?_⟩
      · rw [hval, Real.exp_log hγpos, hlog, Real.exp_log (div_pos hfb hfa)]
        field_simp
      · rw [hval]
        have hC2 : S.c ^ 2 ≠ 0 := pow_ne_zero 2 hC
        constructor
        · intro h
          rcases mul_eq_zero.mp h with h1 | h1
          · rcases mul_eq_zero.mp h1 with h2 | h2
            · rcases mul_eq_zero.mp h2 with h3 | h3
              · exact Or.inl h3
              · exact absurd h3 hC2
            · exact Or.inr (Or.inl (hγ1.mp (by linarith)))
          · exact Or.inr (Or.inr (by linarith))
        · rintro (h | h | h)
          · rw [h]; ring
          · rw [hγ1.mpr h]; ring
          · rw [h]; ring

/-! ## 2. CE-L3: the balance of bodies that exchange energy, read by observers in relative motion -/

/-- **The velocity that the observers moving at `V` along a line read for a body moving at `w`**,
`(w − V)/(1 − κ w V)`: SR-L7's composition with the opposite velocity (`gam_compose_sub`). A
definition; its reading as the velocity those observers read is SA-5 (special relativity at a
place, IMPORT CS-P11, reduced to SR-1's anchors). -/
noncomputable def velIn (κ V w : ℝ) : ℝ := (w - V) / (1 - κ * w * V)

/-- Step of CE-L3: for `κ ≥ 0` and speeds below `C`, `1 − κ w V > 0` (SR-L7, `compose_inside`).
Mathematics. -/
theorem compose_denom_pos {κ V w : ℝ} (hκ : 0 ≤ κ) (hw : κ * w ^ 2 < 1) (hV : κ * V ^ 2 < 1) :
    0 < 1 - κ * w * V := by
  have h := (compose_inside κ w (-V) hκ hw (by rwa [neg_sq])).1
  have e : 1 + κ * w * -V = 1 - κ * w * V := by ring
  rwa [e] at h

/-- Step of CE-L3 (CE_I Step M1.2): the exact split of the composed velocity,
`(w − V)/(1 − κwV) = −V + (1 − κV²) w + κV(1 − κV²) w²/(1 − κwV)`, where `1 − κwV ≠ 0`. The
first two terms are affine in `w`. Mathematics. -/
theorem velIn_split (κ V w : ℝ) (hd : 1 - κ * w * V ≠ 0) :
    velIn κ V w =
      -V + (1 - κ * V ^ 2) * w + κ * V * (1 - κ * V ^ 2) * (w ^ 2 / (1 - κ * w * V)) := by
  unfold velIn
  rw [div_eq_iff hd]
  have e : w ^ 2 / (1 - κ * w * V) * (1 - κ * w * V) = w ^ 2 := div_mul_cancel₀ _ hd
  linear_combination (-(κ * V * (1 - κ * V ^ 2))) * e

/-- Step of CE-L3: the observers on the platform `S` read the velocity itself. Mathematics. -/
theorem velIn_zero (κ w : ℝ) : velIn κ 0 w = w := by
  unfold velIn
  simp

/-- Step of CE-L3 (c): the energy factor of every nonzero speed below `C` is above 1.
Mathematics. -/
theorem one_lt_gam {κ V : ℝ} (hκ : 0 < κ) (hV : κ * V ^ 2 < 1) (hV0 : V ≠ 0) :
    1 < gam κ V := by
  unfold gam
  have h0 : 0 < 1 - κ * V ^ 2 := by linarith
  have hV2 : 0 < V ^ 2 := lt_of_le_of_ne (sq_nonneg V) (Ne.symm (pow_ne_zero 2 hV0))
  have h1 : 0 < κ * V ^ 2 := mul_pos hκ hV2
  have hs : Real.sqrt (1 - κ * V ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hs0 : 0 < Real.sqrt (1 - κ * V ^ 2) := Real.sqrt_pos.2 h0
  rw [lt_div_iff₀ hs0, one_mul]
  exact hs

/-- **Step of CE-L3 (c) on a line: what the moving observers read minus the fixed numbers** (CE_I
M2). For every finite set of bodies with rest energies `E₀`, velocities `ww` below `C` and the fixed
numbers fixed in S's units, `H k = E₀ k · γ(ww k)`, and every `V` below `C`: the energies the
observers moving at `V` read, minus the fixed numbers, add up to
`(γ_V − 1) ΣH − γ_V V (κ Σ H·ww)`. Labels: `hH` the fixed numbers fixed in S's units (a hypothesis);
each body's energy `E₀ γ` read in the moving frame by SR-L16 (`energy_momentum_change_of_frame`;
SA-5, IMPORT reduced to SR-1's anchors). -/
theorem energies_line {ι : Type*} [Fintype ι] {κ : ℝ} (hκ : 0 < κ) (H E₀ ww : ι → ℝ)
    (hww : ∀ k, κ * ww k ^ 2 < 1) (hH : ∀ k, H k = E₀ k * gam κ (ww k)) (V : ℝ)
    (hV : κ * V ^ 2 < 1) :
    ∑ k, E₀ k * gam κ (velIn κ V (ww k)) - ∑ k, H k =
      (gam κ V - 1) * ∑ k, H k - gam κ V * V * (κ * ∑ k, H k * ww k) := by
  have hen : ∀ k, E₀ k * gam κ (velIn κ V (ww k)) =
      gam κ V * H k - gam κ V * V * (κ * (H k * ww k)) := by
    intro k
    have e := (energy_momentum_change_of_frame κ 1 (E₀ k) (ww k) V hκ one_ne_zero (hww k) hV).1
    unfold velIn
    rw [e, hH k]
    ring
  simp only [hen, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Step of CE-L3: the sums over the bodies before minus after, regrouped by the values of the
velocities. For every function `F` of the velocity,
`Σ_i h i F(w i) − Σ_j h' j F(w' j) = Σ_c Δ_c F(c)` over the distinct velocities `c`, with `Δ_c` the
fixed numbers at the velocity `c` before minus after. Every index of bodies, every type of
velocities. Mathematics. -/
theorem sum_regroup_by_velocity {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [DecidableEq α]
    (h : ι → ℝ) (h' : ι' → ℝ) (w : ι → α) (w' : ι' → α) (F : α → ℝ) :
    ∑ i, h i * F (w i) - ∑ j, h' j * F (w' j) =
      ∑ c ∈ Finset.univ.image w ∪ Finset.univ.image w',
        ((∑ i ∈ Finset.univ.filter (fun i => w i = c), h i) -
          ∑ j ∈ Finset.univ.filter (fun j => w' j = c), h' j) * F c := by
  set U := Finset.univ.image w ∪ Finset.univ.image w'
  have h1 : ∑ i, h i * F (w i) =
      ∑ c ∈ U, (∑ i ∈ Finset.univ.filter (fun i => w i = c), h i) * F c := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := U) (g := w)
      (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.mp hi).2]
  have h2 : ∑ j, h' j * F (w' j) =
      ∑ c ∈ U, (∑ j ∈ Finset.univ.filter (fun j => w' j = c), h' j) * F c := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := U) (g := w')
      (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem w' (Finset.mem_univ j)))]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.mp hj).2]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

/-- Step of CE-L3: nothing is exchanged between bodies of different velocity (for every velocity
`u`, the fixed numbers at `u` before and after add up to the same) exactly when
`Σ_i h i F(w i) = Σ_j h' j F(w' j)` for every function `F` of the velocity. Mathematics. -/
theorem agree_iff_every_test {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [DecidableEq α]
    (h : ι → ℝ) (h' : ι' → ℝ) (w : ι → α) (w' : ι' → α) :
    ((∀ u : α, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
        ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) ↔
      ∀ F : α → ℝ, ∑ i, h i * F (w i) = ∑ j, h' j * F (w' j)) := by
  constructor
  · intro hA F
    have e := sum_regroup_by_velocity h h' w w' F
    have e0 : ∑ c ∈ Finset.univ.image w ∪ Finset.univ.image w',
        ((∑ i ∈ Finset.univ.filter (fun i => w i = c), h i) -
          ∑ j ∈ Finset.univ.filter (fun j => w' j = c), h' j) * F c = 0 :=
      Finset.sum_eq_zero (fun c _ => by rw [hA c, sub_self, zero_mul])
    rw [e0] at e
    linarith
  · intro hF u
    have e := hF (fun c => if c = u then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [Finset.sum_ite, Finset.sum_ite] at e
    simp only [Finset.sum_const_zero, add_zero] at e
    exact e

/-- **Step of CE-L3 (a): the defect on a line, exact** (CE_I Step M1.3). For any finite number of
bodies before and after, every fixed numbers `h`, `h'` with their energy balance and their momentum
balance in `S` (`Σ h = Σ h'`, `Σ h w = Σ h' w'`), every velocities below `C` and every `V` below
`C`: the momenta `χ h · velIn` read at `V`, before minus after, add up to
`χ κ V (1 − κV²) [Σ h w²/(1 − κwV) − Σ h' w'²/(1 − κw'V)]`. With `χ = κ` (U-MOM) this is CE_I's
`κ² V (1 − κV²)[…]`. Mathematics, on Step M1.2. -/
theorem defect_line {ι ι' : Type*} [Fintype ι] [Fintype ι'] (κ χ : ℝ) (hκ : 0 < κ)
    (h : ι → ℝ) (h' : ι' → ℝ) (w : ι → ℝ) (w' : ι' → ℝ)
    (hw : ∀ i, κ * w i ^ 2 < 1) (hw' : ∀ j, κ * w' j ^ 2 < 1)
    (hE : ∑ i, h i = ∑ j, h' j) (hP : ∑ i, h i * w i = ∑ j, h' j * w' j)
    (V : ℝ) (hV : κ * V ^ 2 < 1) :
    ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) =
      χ * κ * V * (1 - κ * V ^ 2) *
        (∑ i, h i * w i ^ 2 / (1 - κ * w i * V) - ∑ j, h' j * w' j ^ 2 / (1 - κ * w' j * V)) := by
  have hs : ∀ i, χ * h i * velIn κ V (w i) = χ * (-V * h i + (1 - κ * V ^ 2) * (h i * w i) +
      κ * V * (1 - κ * V ^ 2) * (h i * w i ^ 2 / (1 - κ * w i * V))) := by
    intro i
    rw [velIn_split κ V (w i) (compose_denom_pos hκ.le (hw i) hV).ne']
    ring
  have hs' : ∀ j, χ * h' j * velIn κ V (w' j) = χ * (-V * h' j + (1 - κ * V ^ 2) * (h' j * w' j) +
      κ * V * (1 - κ * V ^ 2) * (h' j * w' j ^ 2 / (1 - κ * w' j * V))) := by
    intro j
    rw [velIn_split κ V (w' j) (compose_denom_pos hκ.le (hw' j) hV).ne']
    ring
  simp only [hs, hs', ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hE, hP]
  ring

/-- **The numerator of a sum of partial fractions** (CE_I Step M1.4). For a finite set `U` of
distinct velocities and coefficients `a c`: `Σ_c a c Π_{c' ≠ c} (1 − κ c' X)`, the polynomial whose
value at `V` is `Σ_c a c /(1 − κ c V)` times `Π_c (1 − κ c V)`. A definition. -/
noncomputable def numPoly (κ : ℝ) (U : Finset ℝ) (a : ℝ → ℝ) : ℝ[X] :=
  ∑ c ∈ U, Polynomial.C (a c) * ∏ c' ∈ U.erase c, (1 - Polynomial.C (κ * c') * Polynomial.X)

/-- Step of CE-L3: the value of `numPoly` at `V`. Mathematics. -/
theorem numPoly_eval (κ : ℝ) (U : Finset ℝ) (a : ℝ → ℝ) (V : ℝ) :
    (numPoly κ U a).eval V = ∑ c ∈ U, a c * ∏ c' ∈ U.erase c, (1 - κ * c' * V) := by
  unfold numPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

/-- Step of CE-L3: where no `1 − κ c V` is zero, `numPoly` at `V` is the sum of the partial
fractions times the product of the denominators. Mathematics. -/
theorem numPoly_eval_good (κ : ℝ) (U : Finset ℝ) (a : ℝ → ℝ) (V : ℝ)
    (hV : ∀ c ∈ U, 1 - κ * c * V ≠ 0) :
    (numPoly κ U a).eval V = (∑ c ∈ U, a c / (1 - κ * c * V)) * ∏ c ∈ U, (1 - κ * c * V) := by
  rw [numPoly_eval, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  have hprod : ∏ c' ∈ U, (1 - κ * c' * V) = (1 - κ * c * V) * ∏ c' ∈ U.erase c, (1 - κ * c' * V) :=
    (Finset.mul_prod_erase U (fun c' => 1 - κ * c' * V) hc).symm
  rw [hprod]
  generalize ∏ c' ∈ U.erase c, (1 - κ * c' * V) = P
  have hd := hV c hc
  field_simp

/-- Step of CE-L3: at the pole `1/(κ m)` of a velocity `m ≠ 0` of `U`, `numPoly` keeps only the
term of `m`, and its product is not zero (the velocities are distinct). Mathematics: CE_I Step
M1.4 multiplies by `(1 − κ c_m v)` and sets `v = 1/(κ c_m)`, which leaves `Δ_m`. -/
theorem numPoly_eval_pole (κ : ℝ) (U : Finset ℝ) (a : ℝ → ℝ) (m : ℝ) (hm : m ∈ U)
    (hκm : κ * m ≠ 0) :
    (numPoly κ U a).eval (1 / (κ * m)) = a m * ∏ c' ∈ U.erase m, (1 - κ * c' * (1 / (κ * m))) ∧
    ∏ c' ∈ U.erase m, (1 - κ * c' * (1 / (κ * m))) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [numPoly_eval, Finset.sum_eq_single_of_mem m hm]
    intro c hc hcm
    have hmc : m ∈ U.erase c := Finset.mem_erase.mpr ⟨Ne.symm hcm, hm⟩
    rw [Finset.prod_eq_zero hmc (by rw [mul_one_div_cancel hκm, sub_self]), mul_zero]
  · rw [Finset.prod_ne_zero_iff]
    intro c hc h0
    have hcm := Finset.ne_of_mem_erase hc
    apply hcm
    have hκ : κ ≠ 0 := left_ne_zero_of_mul hκm
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hκm
    rw [mul_one_div, mul_div_mul_left c m hκ, sub_eq_zero, eq_comm, div_eq_one_iff_eq hm0] at h0
    exact h0

/-- Step of CE-L3: if `numPoly` is the zero polynomial, every coefficient of a nonzero velocity is
zero. Mathematics. -/
theorem numPoly_zero (κ : ℝ) (hκ : κ ≠ 0) (U : Finset ℝ) (a : ℝ → ℝ)
    (h0 : numPoly κ U a = 0) : ∀ c ∈ U, c ≠ 0 → a c = 0 := by
  intro m hm hm0
  obtain ⟨h1, h2⟩ := numPoly_eval_pole κ U a m hm (mul_ne_zero hκ hm0)
  rw [h0, Polynomial.eval_zero] at h1
  rcases mul_eq_zero.mp h1.symm with h | h
  · exact h
  · exact absurd h h2

/-- Step of CE-L3: the degree of `numPoly` is at most the number of distinct velocities less 1.
Mathematics. -/
theorem numPoly_natDegree (κ : ℝ) (U : Finset ℝ) (a : ℝ → ℝ) :
    (numPoly κ U a).natDegree ≤ U.card - 1 := by
  unfold numPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun c hc => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [← Finset.card_erase_of_mem hc]
  have : ∀ c' ∈ U.erase c, (1 - Polynomial.C (κ * c') * Polynomial.X).natDegree ≤ 1 := by
    intro c' _
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one]
    refine max_le (Nat.zero_le _) ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have h2 := Finset.sum_le_sum this
  simpa using h2

/-- Step of CE-L3: the speeds at which no `1 − κ c V` is zero form an infinite set (their
complement is finite). Mathematics. -/
theorem not_poles_infinite (κ : ℝ) (U : Finset ℝ) :
    {V : ℝ | ∀ c ∈ U, 1 - κ * c * V ≠ 0}.Infinite := by
  refine Set.Infinite.mono ?_
    (Set.Finite.infinite_compl (U.image (fun c => 1 / (κ * c))).finite_toSet)
  intro V hV c hc h0
  apply hV
  have hκc : κ * c ≠ 0 := by
    intro h
    rw [h, zero_mul, sub_zero] at h0
    exact one_ne_zero h0
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, hc, ?_⟩)
  rw [div_eq_iff hκc]
  linear_combination h0

/-- Step of CE-L3 (e): with the two balances in `S` (`Σ Δ_c = 0`, `Σ c Δ_c = 0`), the numerator of
`Σ Δ_c/(1 − κcV)` is `κ² V²` times the numerator of `Σ c² Δ_c/(1 − κcV)`: `V = 0` is a double zero
(CE_I Step M1.4: `F(0)` is the energy balance and `F′(0)/κ` the momentum balance). Mathematics:
the two polynomials agree at infinitely many speeds. -/
theorem numPoly_balances (κ : ℝ) (U : Finset ℝ) (Δ : ℝ → ℝ)
    (h0 : ∑ c ∈ U, Δ c = 0) (h1 : ∑ c ∈ U, c * Δ c = 0) :
    numPoly κ U Δ =
      Polynomial.C (κ ^ 2) * Polynomial.X ^ 2 * numPoly κ U (fun c => c ^ 2 * Δ c) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (fun V hV0 => ?_) (not_poles_infinite κ U)
  have hV : ∀ c ∈ U, 1 - κ * c * V ≠ 0 := hV0
  change _ = _
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, numPoly_eval_good κ U _ V hV, numPoly_eval_good κ U _ V hV]
  have key : ∑ c ∈ U, Δ c / (1 - κ * c * V) =
      κ ^ 2 * V ^ 2 * ∑ c ∈ U, c ^ 2 * Δ c / (1 - κ * c * V) := by
    have e : ∀ c ∈ U, Δ c / (1 - κ * c * V) =
        Δ c + κ * V * (c * Δ c) + κ ^ 2 * V ^ 2 * (c ^ 2 * Δ c / (1 - κ * c * V)) := by
      intro c hc
      field_simp [hV c hc]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, h0,
      ← Finset.mul_sum, h1, ← Finset.mul_sum]
    ring
  rw [key]
  ring

/-- Step of CE-L3 (e): with the two balances and the numerator of `Σ c² Δ_c/(1 − κcV)` not zero,
its degree plus 3 is at most the number of distinct velocities. Mathematics. -/
theorem numPoly_degree_three (κ : ℝ) (hκ : κ ≠ 0) (U : Finset ℝ) (Δ : ℝ → ℝ)
    (h0 : ∑ c ∈ U, Δ c = 0) (h1 : ∑ c ∈ U, c * Δ c = 0)
    (hQ : numPoly κ U (fun c => c ^ 2 * Δ c) ≠ 0) :
    (numPoly κ U (fun c => c ^ 2 * Δ c)).natDegree + 3 ≤ U.card := by
  have e := numPoly_balances κ U Δ h0 h1
  have hd := numPoly_natDegree κ U Δ
  rw [e] at hd
  have hc : Polynomial.C (κ ^ 2) * Polynomial.X ^ 2 ≠ (0 : ℝ[X]) := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_C_mul_X_pow 2 _ (pow_ne_zero 2 hκ), Polynomial.natDegree_zero] at this
    exact absurd this (by norm_num)
  rw [Polynomial.natDegree_mul hc hQ, Polynomial.natDegree_C_mul_X_pow 2 _ (pow_ne_zero 2 hκ)] at hd
  omega

/-- **Step of CE-L3 (b) and (e) on a line** (CE_I Step M1.4). For any finite number of bodies before
and after, every fixed numbers with their two balances in `S`, every velocities below `C`, every
`κ > 0` and every unit of momentum `χ ≠ 0`, with `D(V)` the momenta `χ h · velIn` read at `V`
before minus after:

* for every open interval of speeds `(V₁, V₂)` below `C`, `D` is zero on it exactly when nothing is
  exchanged, velocity by velocity;
* `D` is zero at every speed below `C` exactly when nothing is exchanged, velocity by velocity;
* if something is exchanged, the number `K` of distinct velocities is at least 3, and every finite
  set of nonzero speeds below `C` at which `D` is zero has at most `K − 3` elements.

Mathematics: partial fractions, a polynomial with infinitely many roots is zero
(`Polynomial.eq_zero_of_infinite_isRoot`), a nonzero polynomial has at most its degree of roots
(`Polynomial.card_roots'`). -/
theorem line_kept_iff_and_speeds {ι ι' : Type*} [Fintype ι] [Fintype ι'] (κ χ : ℝ) (hκ : 0 < κ)
    (hχ : χ ≠ 0) (h : ι → ℝ) (h' : ι' → ℝ) (w : ι → ℝ) (w' : ι' → ℝ)
    (hw : ∀ i, κ * w i ^ 2 < 1) (hw' : ∀ j, κ * w' j ^ 2 < 1)
    (hE : ∑ i, h i = ∑ j, h' j) (hP : ∑ i, h i * w i = ∑ j, h' j * w' j) :
    (∀ V₁ V₂ : ℝ, V₁ < V₂ → κ * V₁ ^ 2 < 1 → κ * V₂ ^ 2 < 1 →
      ((∀ V ∈ Set.Ioo V₁ V₂,
          ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) = 0) ↔
        ∀ u : ℝ, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
          ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j)) ∧
    ((∀ V : ℝ, κ * V ^ 2 < 1 →
        ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) = 0) ↔
      ∀ u : ℝ, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
        ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) ∧
    (¬ (∀ u : ℝ, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
          ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) →
      3 ≤ (Finset.univ.image w ∪ Finset.univ.image w').card ∧
      ∀ Z : Finset ℝ, (∀ V ∈ Z, κ * V ^ 2 < 1 ∧ V ≠ 0 ∧
          ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) = 0) →
        Z.card ≤ (Finset.univ.image w ∪ Finset.univ.image w').card - 3) := by
  set U := Finset.univ.image w ∪ Finset.univ.image w' with hU
  set Δ : ℝ → ℝ := fun c => (∑ i ∈ Finset.univ.filter (fun i => w i = c), h i) -
    ∑ j ∈ Finset.univ.filter (fun j => w' j = c), h' j with hΔ
  set Agree := ∀ u : ℝ, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
    ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j with hAgree
  have hκ0 : κ ≠ 0 := hκ.ne'
  -- the velocities lie in the range of speeds
  have hUr : ∀ c ∈ U, κ * c ^ 2 < 1 := by
    intro c hc
    rcases Finset.mem_union.mp hc with h1 | h1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
      exact hw i
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
      exact hw' j
  -- the two balances, regrouped by velocity
  have hΔ0 : ∑ c ∈ U, Δ c = 0 := by
    have e := sum_regroup_by_velocity h h' w w' (fun _ => 1)
    simp only [mul_one] at e
    rw [← e, hE, sub_self]
  have hΔ1 : ∑ c ∈ U, c * Δ c = 0 := by
    have e := sum_regroup_by_velocity h h' w w' (fun c => c)
    rw [hP, sub_self] at e
    rw [e]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  -- the defect, regrouped
  have hD : ∀ V : ℝ, κ * V ^ 2 < 1 →
      ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) =
        χ * κ * V * (1 - κ * V ^ 2) * ∑ c ∈ U, c ^ 2 * Δ c / (1 - κ * c * V) := by
    intro V hV
    rw [defect_line κ χ hκ h h' w w' hw hw' hE hP V hV]
    congr 1
    have e := sum_regroup_by_velocity h h' w w' (fun c => c ^ 2 / (1 - κ * c * V))
    simp only [← mul_div_assoc] at e
    rw [e]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  -- the numerator polynomial
  set Q := numPoly κ U (fun c => c ^ 2 * Δ c) with hQ
  have hgood : ∀ V : ℝ, κ * V ^ 2 < 1 → ∀ c ∈ U, 1 - κ * c * V ≠ 0 :=
    fun V hV c hc => (compose_denom_pos hκ.le (hUr c hc) hV).ne'
  have hroot : ∀ V : ℝ, κ * V ^ 2 < 1 → V ≠ 0 →
      ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) = 0 → Q.IsRoot V := by
    intro V hV hV0 hzero
    rw [hD V hV] at hzero
    have hne : χ * κ * V * (1 - κ * V ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hχ hκ0) hV0) (by linarith)
    have hG : ∑ c ∈ U, c ^ 2 * Δ c / (1 - κ * c * V) = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | h1
      · exact absurd h1 hne
      · exact h1
    change Q.eval V = 0
    rw [hQ, numPoly_eval_good κ U _ V (hgood V hV), hG, zero_mul]
  -- `Q = 0` exactly when every Δ is zero
  have hQ0 : Q = 0 → ∀ c ∈ U, Δ c = 0 := by
    intro h0
    have hnz : ∀ c ∈ U, c ≠ 0 → Δ c = 0 := by
      intro c hc hc0
      have := numPoly_zero κ hκ0 U _ h0 c hc hc0
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) hc0
      · exact h1
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0
      have e := Finset.add_sum_erase U Δ hc
      rw [Finset.sum_eq_zero (fun c' hc' => hnz c' (Finset.mem_of_mem_erase hc')
        (Finset.ne_of_mem_erase hc')), add_zero, hΔ0] at e
      exact e
    · exact hnz c hc hc0
  have hAgreeΔ : (∀ c ∈ U, Δ c = 0) → Agree := by
    intro h0 u
    by_cases hu : u ∈ U
    · have := h0 u hu
      simp only [hΔ] at this
      linarith
    · have e1 : Finset.univ.filter (fun i => w i = u) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr (fun i _ hi => hu ?_)
        rw [← hi]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
      have e2 : Finset.univ.filter (fun j => w' j = u) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr (fun j _ hj => hu ?_)
        rw [← hj]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem w' (Finset.mem_univ j))
      rw [e1, e2, Finset.sum_empty, Finset.sum_empty]
  -- with the distributions the same, the defect is zero at every speed
  have hback : Agree → ∀ V : ℝ, κ * V ^ 2 < 1 →
      ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) = 0 := by
    intro hA V _
    have e := (agree_iff_every_test h h' w w').mp hA (fun c => velIn κ V c)
    simp only [mul_assoc, ← Finset.mul_sum, e, sub_self]
  -- (b): zero on an open interval of speeds exactly when nothing is exchanged
  have hb : ∀ V₁ V₂ : ℝ, V₁ < V₂ → κ * V₁ ^ 2 < 1 → κ * V₂ ^ 2 < 1 →
      ((∀ V ∈ Set.Ioo V₁ V₂,
          ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) = 0) ↔ Agree) := by
    intro V₁ V₂ h12 h1 h2
    have hIoo : ∀ V ∈ Set.Ioo V₁ V₂, κ * V ^ 2 < 1 := by
      intro V hV
      obtain ⟨hV1, hV2⟩ := hV
      rcases le_total 0 V with h0 | h0
      · nlinarith
      · nlinarith
    refine ⟨fun hz => ?_, fun hA V hV => hback hA V (hIoo V hV)⟩
    apply hAgreeΔ
    apply hQ0
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun V hV => ?_)
      ((Set.Ioo_infinite h12).sdiff (Set.finite_singleton 0))
    obtain ⟨hV, hV0⟩ := hV
    exact hroot V (hIoo V hV) hV0 (hz V hV)
  refine ⟨hb, ⟨fun hz => ?_, hback⟩, fun hn => ?_⟩
  · -- (b) on the whole range of speeds, through one interval inside it
    have hr : κ * (1 / (κ + 1)) ^ 2 < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith
    have hr' : κ * (-(1 / (κ + 1))) ^ 2 < 1 := by rwa [neg_sq]
    have hlt : -(1 / (κ + 1)) < 1 / (κ + 1) := by
      have : 0 < 1 / (κ + 1) := by positivity
      linarith
    refine (hb _ _ hlt hr' hr).mp (fun V hV => hz V ?_)
    obtain ⟨hV1, hV2⟩ := hV
    rcases le_total 0 V with h0 | h0
    · nlinarith
    · nlinarith
  · -- (e)
    have hQne : Q ≠ 0 := fun h0 => hn (hAgreeΔ (hQ0 h0))
    have hdeg := numPoly_degree_three κ hκ0 U Δ hΔ0 hΔ1 hQne
    refine ⟨by omega, fun Z hZ => ?_⟩
    have hsub : Z ⊆ Q.roots.toFinset := by
      intro V hV
      obtain ⟨hVr, hV0, hVz⟩ := hZ V hV
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr (hroot V hVr hV0 hVz))
    have hdeg' : Q.natDegree + 3 ≤ U.card := hdeg
    calc Z.card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ U.card - 3 := Nat.le_sub_of_add_le hdeg'

/-- **The numerator of the velocity read by observers moving at `V`, in every direction** (CE_I
Step M1.1): `N(w) = w + (κγ_V²/(1 + γ_V)) (V·w) V − γ_V V`, `γ_V = gam κ |V|`; it is affine in `w`.
(With `κγ_V²/(1 + γ_V) = (γ_V − 1)/|V|²` for `V ≠ 0`, this is CE_I's
`w + (γ_V − 1)(n·w) n − γ_V V`.) A definition. -/
noncomputable def boostNum (κ : ℝ) (V w : E) : E :=
  w + (κ * gam κ ‖V‖ ^ 2 / (1 + gam κ ‖V‖) * inner ℝ V w) • V - gam κ ‖V‖ • V

/-- **The velocity that the observers moving at `V` read for a body moving at `w`, in every
direction** (CE_I Step M1.1; CHECK-CE-I k2 (b), the boost of the four-velocity):
`w′ = N(w)/(γ_V (1 − κ V·w))`. A definition in the Lean; its reading as the velocity those
observers read is SA-5 for every direction (special relativity at a place, IMPORT CS-P11, reduced
on a line by SR-1; its component along the motion is SR-L7's composition, `boostVel_along`). -/
noncomputable def boostVel (κ : ℝ) (V w : E) : E :=
  (gam κ ‖V‖ * (1 - κ * inner ℝ V w))⁻¹ • boostNum κ V w

/-- Step of CE-L3 (d): for velocities below `C`, `1 − κ V·w > 0`. Mathematics (Cauchy–Schwarz). -/
theorem boost_denom_pos {κ : ℝ} (hκ : 0 ≤ κ) {V w : E} (hV : κ * ‖V‖ ^ 2 < 1)
    (hw : κ * ‖w‖ ^ 2 < 1) : 0 < 1 - κ * inner ℝ V w := by
  have h1 := abs_real_inner_le_norm V w
  have h2 : (inner ℝ V w) ^ 2 ≤ (‖V‖ * ‖w‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have ha : 0 ≤ κ * ‖V‖ ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have hb : 0 ≤ κ * ‖w‖ ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have h3 : (κ * inner ℝ V w) ^ 2 < 1 := by
    have e : (κ * (‖V‖ * ‖w‖)) ^ 2 = (κ * ‖V‖ ^ 2) * (κ * ‖w‖ ^ 2) := by ring
    have h4 : (κ * inner ℝ V w) ^ 2 ≤ (κ * (‖V‖ * ‖w‖)) ^ 2 := by
      rw [mul_pow, mul_pow κ]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg κ)
    have h5 : (κ * ‖V‖ ^ 2) * (κ * ‖w‖ ^ 2) < 1 := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 hw.le)]
    linarith
  nlinarith [sq_nonneg (1 - κ * inner ℝ V w)]

omit [InnerProductSpace ℝ E] in
/-- Step of CE-L3 (d): the facts of the energy factor `γ_V` used below: `γ_V > 0`,
`γ_V² (1 − κ|V|²) = 1`, and `|V|² · κγ_V²/(1 + γ_V) = γ_V − 1`. Mathematics. -/
theorem gamma_facts {κ : ℝ} {V : E} (hV : κ * ‖V‖ ^ 2 < 1) :
    0 < gam κ ‖V‖ ∧ gam κ ‖V‖ ^ 2 * (1 - κ * ‖V‖ ^ 2) = 1 ∧
    ‖V‖ ^ 2 * (κ * gam κ ‖V‖ ^ 2 / (1 + gam κ ‖V‖)) = gam κ ‖V‖ - 1 := by
  have hpos := gam_pos hV
  have hsq := gam_sq hV
  refine ⟨hpos, hsq, ?_⟩
  have h1 : 1 + gam κ ‖V‖ ≠ 0 := by positivity
  rw [mul_div_assoc', div_eq_iff h1]
  linear_combination (-1) * hsq

/-- Step of CE-L3 (d): `κ|N(w)|² = κ|w|² + γ_V² (1 − κ V·w)² − 1` for every `V` below `C` and
every `w`. Mathematics. -/
theorem boostNum_norm {κ : ℝ} {V : E} (hV : κ * ‖V‖ ^ 2 < 1) (w : E) :
    κ * ‖boostNum κ V w‖ ^ 2 =
      κ * ‖w‖ ^ 2 + gam κ ‖V‖ ^ 2 * (1 - κ * inner ℝ V w) ^ 2 - 1 := by
  obtain ⟨hγ, hsq, hF1⟩ := gamma_facts hV
  set γ := gam κ ‖V‖
  set β := κ * γ ^ 2 / (1 + γ) with hβ
  set a := inner ℝ V w
  have hF2 : β * (1 + γ) = κ * γ ^ 2 := by
    rw [hβ]
    field_simp
  have e : boostNum κ V w = w + (β * a - γ) • V := by
    unfold boostNum
    rw [sub_smul, add_sub_assoc]
  rw [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  have hF1' : ‖V‖ ^ 2 * β - (γ - 1) = 0 := by rw [hF1]; ring
  have hF2' : β * (1 + γ) - κ * γ ^ 2 = 0 := by rw [hF2]; ring
  linear_combination (κ * a ^ 2 * β - 2 * κ * γ * a) * hF1' + κ * a ^ 2 * hF2' - hsq

/-- **Step of CE-L3 (d): the energy factor in the moving frame, every direction** (CE_I Step M1.5;
CHECK-CE-I k2 (b)). For velocities `V`, `w` below `C`: the velocity read at `V` is below `C`, and
`γ(w′) = γ_V γ(w)(1 − κ V·w)`. Mathematics, with SR-L5 (`coeff_eq_gam`). -/
theorem boostVel_gam {κ : ℝ} (hκ : 0 ≤ κ) {V w : E} (hV : κ * ‖V‖ ^ 2 < 1)
    (hw : κ * ‖w‖ ^ 2 < 1) :
    κ * ‖boostVel κ V w‖ ^ 2 < 1 ∧
    gam κ ‖boostVel κ V w‖ = gam κ ‖V‖ * gam κ ‖w‖ * (1 - κ * inner ℝ V w) := by
  obtain ⟨hγ, -, -⟩ := gamma_facts hV
  have hq := boost_denom_pos hκ hV hw
  have hγw := gam_pos hw
  have hγw2 := gam_sq hw
  have hN := boostNum_norm hV w
  set D := gam κ ‖V‖ * (1 - κ * inner ℝ V w) with hD
  have hD0 : 0 < D := mul_pos hγ hq
  have hbv : ‖boostVel κ V w‖ ^ 2 = ‖boostNum κ V w‖ ^ 2 / D ^ 2 := by
    unfold boostVel
    rw [← hD, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_eq_div]
  have hA : 0 < D * gam κ ‖w‖ := mul_pos hD0 hγw
  have hsq : (D * gam κ ‖w‖) ^ 2 * (1 - κ * ‖boostVel κ V w‖ ^ 2) = 1 := by
    rw [hbv]
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0.ne'
    have e : κ * (‖boostNum κ V w‖ ^ 2 / D ^ 2) = (κ * ‖w‖ ^ 2 + D ^ 2 - 1) / D ^ 2 := by
      rw [mul_div_assoc', hN, hD, mul_pow]
    rw [e]
    field_simp
    linear_combination hγw2
  obtain ⟨h0, h1⟩ := coeff_eq_gam _ κ _ hA hsq
  refine ⟨by linarith, ?_⟩
  rw [← h1, hD]
  ring

/-- Step of CE-L3 (d): the observers on the platform `S` (`V = 0`) read the velocity itself.
Mathematics. -/
theorem boostVel_zero (κ : ℝ) (w : E) : boostVel κ 0 w = w := by
  unfold boostVel boostNum
  simp [gam_zero]

/-- **Step of CE-L3 (d): along the motion, the velocity's component is SR-L7's composition.** For
every unit direction `n`, every speed `v` below `C` and every velocity `w` below `C`: the component
along `n` of the velocity read by the observers moving at `v n` is `velIn κ v (n·w)`.
Mathematics. -/
theorem boostVel_along {κ : ℝ} (hκ : 0 ≤ κ) {n : E} (hn : ‖n‖ = 1) {v : ℝ}
    (hv : κ * v ^ 2 < 1) {w : E} (hw : κ * ‖w‖ ^ 2 < 1) :
    inner ℝ n (boostVel κ (v • n) w) = velIn κ v (inner ℝ n w) := by
  have hVn : ‖v • n‖ = |v| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
  have hV : κ * ‖v • n‖ ^ 2 < 1 := by rwa [hVn, sq_abs]
  have hgabs : gam κ |v| = gam κ v := by
    unfold gam
    rw [sq_abs]
  have hgv : gam κ ‖v • n‖ = gam κ v := by rw [hVn, hgabs]
  obtain ⟨hγ, -, hF1⟩ := gamma_facts hV
  rw [hVn, sq_abs, hgabs] at hF1
  rw [hgv] at hγ
  have hq := boost_denom_pos hκ hV hw
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  set c := inner ℝ n w with hc
  have hVw : inner ℝ (v • n) w = v * c := by rw [inner_smul_left]; simp [hc]
  rw [hVw] at hq
  have hNn : inner ℝ n (boostNum κ (v • n) w) = gam κ v * (c - v) := by
    unfold boostNum
    simp only [inner_sub_right, inner_add_right, inner_smul_right, hnn, hVw, hgv, ← hc]
    linear_combination c * hF1
  unfold boostVel velIn
  rw [inner_smul_right, hNn, hgv, hVw]
  have hd : 1 - κ * c * v ≠ 0 := by
    have : 1 - κ * c * v = 1 - κ * (v * c) := by ring
    rw [this]
    exact hq.ne'
  field_simp

/-- Step of CE-L3 (d): `Σ h·N(w)` depends only on the totals `Σ h` and `Σ h w`: `N` is affine.
Mathematics. -/
theorem sum_boostNum {ι : Type*} [Fintype ι] (κ : ℝ) (V : E) (h : ι → ℝ) (w : ι → E) :
    ∑ i, h i • boostNum κ V (w i) =
      ∑ i, h i • w i +
        (κ * gam κ ‖V‖ ^ 2 / (1 + gam κ ‖V‖) * inner ℝ V (∑ i, h i • w i)) • V -
        (gam κ ‖V‖ * ∑ i, h i) • V := by
  have e : ∀ i, h i • boostNum κ V (w i) =
      h i • w i + (κ * gam κ ‖V‖ ^ 2 / (1 + gam κ ‖V‖) * inner ℝ V (h i • w i)) • V -
        (gam κ ‖V‖ * h i) • V := by
    intro i
    unfold boostNum
    rw [inner_smul_right]
    module
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.mul_sum, ← Finset.mul_sum, ← inner_sum]

/-- **Step of CE-L3 (d): the defect in every direction, exact** (CE_I Step M1.3). For any finite
number of bodies, every fixed numbers with their two balances in `S` (`Σ h = Σ h'`,
`Σ h w = Σ h' w'`), every velocities below `C`, every unit of momentum `χ` and every `V` below `C`:
the momenta `χ h w′` read at `V`, before minus after, add up to
`(χ/γ_V) [Σ h (q/(1 − q)) N(w) − Σ h' (q'/(1 − q')) N(w')]`, `q = κ V·w`. Mathematics. -/
theorem defect_every_direction {ι ι' : Type*} [Fintype ι] [Fintype ι'] {κ : ℝ} (hκ : 0 ≤ κ)
    (χ : ℝ) (h : ι → ℝ) (h' : ι' → ℝ) (w : ι → E) (w' : ι' → E)
    (hw : ∀ i, κ * ‖w i‖ ^ 2 < 1) (hw' : ∀ j, κ * ‖w' j‖ ^ 2 < 1)
    (hE : ∑ i, h i = ∑ j, h' j) (hP : ∑ i, h i • w i = ∑ j, h' j • w' j)
    (V : E) (hV : κ * ‖V‖ ^ 2 < 1) :
    ∑ i, (χ * h i) • boostVel κ V (w i) - ∑ j, (χ * h' j) • boostVel κ V (w' j) =
      (χ / gam κ ‖V‖) •
        (∑ i, (h i * (κ * inner ℝ V (w i) / (1 - κ * inner ℝ V (w i)))) • boostNum κ V (w i) -
          ∑ j, (h' j * (κ * inner ℝ V (w' j) / (1 - κ * inner ℝ V (w' j)))) •
            boostNum κ V (w' j)) := by
  obtain ⟨hγ, -, -⟩ := gamma_facts hV
  have hb : ∀ u : E, κ * ‖u‖ ^ 2 < 1 → ∀ k : ℝ, (χ * k) • boostVel κ V u =
      (χ / gam κ ‖V‖) • (k • boostNum κ V u +
        (k * (κ * inner ℝ V u / (1 - κ * inner ℝ V u))) • boostNum κ V u) := by
    intro u hu k
    have hq := (boost_denom_pos hκ hV hu).ne'
    unfold boostVel
    rw [← add_smul, smul_smul, smul_smul]
    congr 1
    field_simp
    ring
  have e1 : ∑ i, (χ * h i) • boostVel κ V (w i) = (χ / gam κ ‖V‖) •
      (∑ i, h i • boostNum κ V (w i) +
        ∑ i, (h i * (κ * inner ℝ V (w i) / (1 - κ * inner ℝ V (w i)))) • boostNum κ V (w i)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => hb (w i) (hw i) (h i))
  have e2 : ∑ j, (χ * h' j) • boostVel κ V (w' j) = (χ / gam κ ‖V‖) •
      (∑ j, h' j • boostNum κ V (w' j) +
        ∑ j, (h' j * (κ * inner ℝ V (w' j) / (1 - κ * inner ℝ V (w' j)))) •
          boostNum κ V (w' j)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => hb (w' j) (hw' j) (h' j))
  have hNN : ∑ i, h i • boostNum κ V (w i) = ∑ j, h' j • boostNum κ V (w' j) := by
    rw [sum_boostNum κ V h w, sum_boostNum κ V h' w', hE, hP]
  rw [e1, e2, hNN, ← smul_sub]
  congr 1
  abel

/-- **Step of CE-L3 (d): the variable keeps both balances for every relative velocity, in every
direction** (CE_I Step M1.5; the form of SR-L16, `balance_kept_in_every_frame`, for every
direction). For any finite number of bodies with rest energies `E₀`, `E₀'` and velocities below
`C`, both balances in `S` with each body's energy `E₀ γ(w)` and momentum `χ E₀ γ(w) w`, and every
`V` below `C`: the same two balances hold for the observers moving at `V`. Labels: the energy
`E₀ γ` and the momentum (SA-5 with A3-M, as SR-1 carries them; IMPORT reduced); `χ ≠ 0`
mathematics. -/
theorem variable_every_direction {ι ι' : Type*} [Fintype ι] [Fintype ι'] {κ : ℝ} (hκ : 0 ≤ κ)
    (χ : ℝ) (E₀ : ι → ℝ) (E₀' : ι' → ℝ) (w : ι → E) (w' : ι' → E)
    (hw : ∀ i, κ * ‖w i‖ ^ 2 < 1) (hw' : ∀ j, κ * ‖w' j‖ ^ 2 < 1)
    (hE : ∑ i, E₀ i * gam κ ‖w i‖ = ∑ j, E₀' j * gam κ ‖w' j‖)
    (hP : ∑ i, (χ * (E₀ i * gam κ ‖w i‖)) • w i = ∑ j, (χ * (E₀' j * gam κ ‖w' j‖)) • w' j)
    (hχ : χ ≠ 0) (V : E) (hV : κ * ‖V‖ ^ 2 < 1) :
    ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ = ∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ ∧
    ∑ i, (χ * (E₀ i * gam κ ‖boostVel κ V (w i)‖)) • boostVel κ V (w i) =
      ∑ j, (χ * (E₀' j * gam κ ‖boostVel κ V (w' j)‖)) • boostVel κ V (w' j) := by
  obtain ⟨hγ, -, -⟩ := gamma_facts hV
  have hP' : ∑ i, (E₀ i * gam κ ‖w i‖) • w i = ∑ j, (E₀' j * gam κ ‖w' j‖) • w' j := by
    have e := congrArg (fun x => χ⁻¹ • x) hP
    simp only [Finset.smul_sum, smul_smul] at e
    simpa only [← mul_assoc, inv_mul_cancel₀ hχ, one_mul] using e
  -- per body, the energy and the momentum read by the observers moving at `V`
  have hen : ∀ (k : ℝ) (u : E), κ * ‖u‖ ^ 2 < 1 → k * gam κ ‖boostVel κ V u‖ =
      gam κ ‖V‖ * (k * gam κ ‖u‖) - gam κ ‖V‖ * κ * inner ℝ V ((k * gam κ ‖u‖) • u) := by
    intro k u hu
    rw [(boostVel_gam hκ hV hu).2, inner_smul_right]
    ring
  have hmo : ∀ (k : ℝ) (u : E), κ * ‖u‖ ^ 2 < 1 →
      (χ * (k * gam κ ‖boostVel κ V u‖)) • boostVel κ V u =
        χ • ((k * gam κ ‖u‖) • boostNum κ V u) := by
    intro k u hu
    have hq := (boost_denom_pos hκ hV hu).ne'
    rw [(boostVel_gam hκ hV hu).2]
    unfold boostVel
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  constructor
  · simp only [fun i => hen (E₀ i) (w i) (hw i), fun j => hen (E₀' j) (w' j) (hw' j),
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, hE, hP']
  · simp only [fun i => hmo (E₀ i) (w i) (hw i), fun j => hmo (E₀' j) (w' j) (hw' j),
      ← Finset.smul_sum]
    rw [sum_boostNum, sum_boostNum, hE, hP']

/-- **Step of CE-L3 (c) in every direction** (CE_I M2). With the fixed numbers fixed in S's units,
`h = E₀ γ(w)`: the energies the observers moving at `V` read, minus the fixed numbers, add up to
`(γ_V − 1) Σ h − γ_V κ V·(Σ h w)`. Labels: `hfix` the fixed numbers fixed in S's units (a
hypothesis); the energy `E₀ γ` (SA-5; IMPORT reduced). -/
theorem energies_every_direction {ι : Type*} [Fintype ι] {κ : ℝ} (hκ : 0 ≤ κ)
    (h E₀ : ι → ℝ) (w : ι → E) (hw : ∀ i, κ * ‖w i‖ ^ 2 < 1)
    (hfix : ∀ i, h i = E₀ i * gam κ ‖w i‖) (V : E) (hV : κ * ‖V‖ ^ 2 < 1) :
    ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i =
      (gam κ ‖V‖ - 1) * ∑ i, h i - gam κ ‖V‖ * (κ * inner ℝ V (∑ i, h i • w i)) := by
  have e : ∀ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ =
      gam κ ‖V‖ * h i - gam κ ‖V‖ * κ * inner ℝ V (h i • w i) := by
    intro i
    rw [(boostVel_gam hκ hV (hw i)).2, inner_smul_right, hfix i]
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum]
  ring

/-- Step of CE-L3 (d): along a unit direction `n`, with `V = v n`, the component of the momenta
`χ h w′` before minus after is the line sum of `χ h · velIn κ v (n·w)`. Mathematics. -/
theorem component_defect {ι ι' : Type*} [Fintype ι] [Fintype ι'] {κ : ℝ} (hκ : 0 ≤ κ)
    (χ : ℝ) (h : ι → ℝ) (h' : ι' → ℝ) (w : ι → E) (w' : ι' → E)
    (hw : ∀ i, κ * ‖w i‖ ^ 2 < 1) (hw' : ∀ j, κ * ‖w' j‖ ^ 2 < 1)
    {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : κ * v ^ 2 < 1) :
    inner ℝ n (∑ i, (χ * h i) • boostVel κ (v • n) (w i) -
        ∑ j, (χ * h' j) • boostVel κ (v • n) (w' j)) =
      ∑ i, χ * h i * velIn κ v (inner ℝ n (w i)) -
        ∑ j, χ * h' j * velIn κ v (inner ℝ n (w' j)) := by
  simp only [inner_sub_right, inner_sum, inner_smul_right, boostVel_along hκ hn hv (hw _),
    boostVel_along hκ hn hv (hw' _)]

/-- Step of CE-L3 (d): the components of the velocities along a unit direction lie below `C`.
Mathematics (Cauchy–Schwarz). -/
theorem component_in_range {κ : ℝ} (hκ : 0 ≤ κ) {n : E} (hn : ‖n‖ = 1) {u : E}
    (hu : κ * ‖u‖ ^ 2 < 1) : κ * (inner ℝ n u) ^ 2 < 1 := by
  have h1 := abs_real_inner_le_norm n u
  rw [hn, one_mul] at h1
  have h2 : (inner ℝ n u) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

/-- Step of CE-L3 (d): along a direction that separates the velocities (the component is one to
one on them), nothing is exchanged between bodies of different component exactly when nothing is
exchanged between bodies of different velocity. Every map one to one on the velocities.
Mathematics. -/
theorem agree_map {ι ι' α β : Type*} [Fintype ι] [Fintype ι'] [DecidableEq α] [DecidableEq β]
    (h : ι → ℝ) (h' : ι' → ℝ) (w : ι → α) (w' : ι' → α) (φ : α → β)
    (hφ : Set.InjOn φ (Set.range w ∪ Set.range w')) :
    (∀ c : β, ∑ i ∈ Finset.univ.filter (fun i => φ (w i) = c), h i =
        ∑ j ∈ Finset.univ.filter (fun j => φ (w' j) = c), h' j) ↔
      ∀ u : α, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
        ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j := by
  rw [agree_iff_every_test h h' (fun i => φ (w i)) (fun j => φ (w' j)),
    agree_iff_every_test h h' w w']
  constructor
  · intro hG F
    by_cases hne : (Set.range w ∪ Set.range w').Nonempty
    · have : Nonempty α := ⟨hne.some⟩
      have key := hG (fun c => F (Function.invFunOn φ (Set.range w ∪ Set.range w') c))
      have hl : ∀ u ∈ Set.range w ∪ Set.range w',
          Function.invFunOn φ (Set.range w ∪ Set.range w') (φ u) = u :=
        fun u hu => hφ.leftInvOn_invFunOn hu
      simp only [hl (w _) (Or.inl ⟨_, rfl⟩), hl (w' _) (Or.inr ⟨_, rfl⟩)] at key
      exact key
    · have h1 : IsEmpty ι := ⟨fun i => hne ⟨w i, Or.inl ⟨i, rfl⟩⟩⟩
      have h2 : IsEmpty ι' := ⟨fun j => hne ⟨w' j, Or.inr ⟨j, rfl⟩⟩⟩
      simp
  · intro hF G
    exact hF (fun u => G (φ u))

/-- Step of CE-L3 (d): for every finite set of nonzero vectors there is a vector orthogonal to none
of them (finitely many planes do not cover the sphere: CE_I P19). Mathematics, by induction on
the set. -/
theorem exists_not_orthogonal (Ds : Finset E) (hDs : ∀ d ∈ Ds, d ≠ 0) :
    ∃ m : E, ∀ d ∈ Ds, inner ℝ m d ≠ (0 : ℝ) := by
  classical
  induction Ds using Finset.induction_on with
  | empty => exact ⟨0, fun d hd => absurd hd (Finset.notMem_empty d)⟩
  | insert d₀ Ds hd₀ ih =>
    obtain ⟨m', hm'⟩ := ih (fun d hd => hDs d (Finset.mem_insert_of_mem hd))
    have hd₀0 : d₀ ≠ 0 := hDs d₀ (Finset.mem_insert_self d₀ Ds)
    by_cases h0 : inner ℝ m' d₀ = (0 : ℝ)
    · obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
        (insert (0 : ℝ) (Ds.image (fun d => -inner ℝ m' d / inner ℝ d₀ d)))
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact ht (Finset.mem_insert_self 0 _)
      refine ⟨m' + t • d₀, fun d hd => ?_⟩
      rw [inner_add_left, inner_smul_left]
      simp only [conj_trivial]
      rcases Finset.mem_insert.mp hd with rfl | hd
      · rw [h0, zero_add]
        exact mul_ne_zero ht0 (inner_self_ne_zero.mpr hd₀0)
      · intro hz
        by_cases hdd : inner ℝ d₀ d = (0 : ℝ)
        · rw [hdd, mul_zero, add_zero] at hz
          exact hm' d hd hz
        · apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd, ?_⟩)
          field_simp
          linarith
    · exact ⟨m', fun d hd => by
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact h0
        · exact hm' d hd⟩

/-- Step of CE-L3 (d): for every finite set of velocities of which some differ, there is a unit
direction along which their components are all distinct. Mathematics. -/
theorem exists_separating (T : Finset E) (hT : ∃ u ∈ T, ∃ u' ∈ T, u ≠ u') :
    ∃ n : E, ‖n‖ = 1 ∧ Set.InjOn (fun u => inner ℝ n u) (T : Set E) := by
  classical
  set Ds := ((T ×ˢ T).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2) with hDs
  have hD0 : ∀ d ∈ Ds, d ≠ 0 := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
  obtain ⟨m, hm⟩ := exists_not_orthogonal Ds hD0
  obtain ⟨u, hu, u', hu', huu⟩ := hT
  have hmem : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a - b ∈ Ds := fun a ha b hb hab =>
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm _ (hmem u hu u' hu' huu) (inner_zero_left _)
  have hnm : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  refine ⟨‖m‖⁻¹ • m, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnm.ne'], ?_⟩
  intro a ha b hb hab
  by_contra hne
  apply hm _ (hmem a ha b hb hne)
  simp only [inner_smul_left, conj_trivial] at hab
  rw [inner_sub_right]
  have := mul_left_cancel₀ (inv_ne_zero hnm.ne') hab
  rw [this, sub_self]

open scoped Classical in
/-- **CE-L3. With each body's energy held as one fixed number, a momentum balance kept on a
platform is kept by observers in relative motion exactly when nothing is exchanged** (CE_I M1, M2,
M1.4, M1.5; its section 5).

The author (3 December 2026, msg_1248): "This would violate the f dot dr requirement of all frames of all objects in the frame of reference that we're calculating."

For any finite number of bodies before (`ι`) and after (`ι'`) an exchange of any form, every
`κ = 1/C² > 0`, every unit of momentum `χ ≠ 0` (U-MOM's `χ = κ` is an instance), every fixed
numbers `h`, `h'` (the object tested) whose energy balance is kept on the platform `S`
(`hE : Σ h = Σ h'`), and every real inner-product space `E` of velocities:

* **On a line.** For every velocities below `C`, every momenta `p V i` held by the observers moving
  at `V` with A3-M (`p V i = χ h i · velIn κ V (w i)`) and the momentum balance kept on `S`
  (`Σ p 0 = Σ p' 0`), with `D(V)` the momenta at `V` before minus after:
  * **(a)** `D(V) = χκV(1 − κV²)[Σ h w²/(1 − κwV) − Σ h' w'²/(1 − κw'V)]` for every `V` below `C`;
  * **(b)** for every open interval of speeds below `C`, `D` is zero on it exactly when, for every
    velocity `u`, the fixed numbers at `u` before and after add up to the same (nothing is
    exchanged between bodies of different velocity); and then `D` is zero at every `V`;
  * **(c)** with the fixed numbers fixed in S's units (`h = E₀ γ(w)`, `h' = E₀' γ(w')`), the
    energies the moving observers read minus the fixed numbers are
    `(γ_V − 1)H − γ_V V P` before and after alike (`H = Σ h`, `P = κ Σ h w`); where `P = 0` they
    are `H(e^(ln γ_V) − 1)`, positive for every `V ≠ 0` when `H > 0`;
  * **(e)** if something is exchanged, the number `K` of distinct velocities, before and after
    together, is at least 3, and the balance holds at no more than `K − 3` nonzero relative
    velocities `V` below `C` along the line (taken with their sign; so at no more than `K − 3`
    speeds);
  * the variable keeps both balances at every `V` (`balance_kept_in_every_frame`, called).
* **(d) In every real inner-product space of velocities.** With the velocity read at `V` the boost
  `boostVel κ V w` and A3-M (`p V i = (χ h i) • boostVel κ V (w i)`): the defect in every direction,
  `(χ/γ_V)[Σ h (q/(1 − q)) N(w) − Σ h' (q'/(1 − q')) N(w')]`; its component along every unit
  direction `n`, with `V = v n`, is (a) with the components `n·w`; along every direction that
  separates the velocities, the iff (b) on every open interval of speeds; such a direction exists
  whenever velocities differ; so the balance is kept for every relative velocity in every direction
  exactly when nothing is exchanged; (e) along every separating direction; (c) in every
  direction; and the variable keeps both balances for every relative velocity in every direction.
* **Without A3-M.** With each body's momentum held as one vector for every observer
  (`p V i = p 0 i`), the balance kept on `S` is kept for every `V`: no failure follows (CHECK-CE-I
  k2 (f)). The fixed numbers' energy balance `hE` has no `V` in it: it is the same equation for
  every observer.

Class: any number of bodies, every fixed numbers, every velocities and every relative velocity
below `C`, every direction, every real inner-product space; no body, centre, number of bodies,
chosen clock, power or region named by `L` is in a hypothesis
(there is no difference between inside and outside `L`). GENERAL under G3. Every statement is
exact. The 3 of `K − 3` is a number
the mathematics produces: the two balances make `V = 0` a double zero of a polynomial of degree at
most `K − 1`.

Labels: `κ` (C the unit of speed, registry 3.2); `χ` a unit (U-MOM); `h`, `h'` the object tested
(comparison side), quantified and never assumed; `hE` and the momentum balance on `S`: A3.1 and
A3.4 kept on the platform `S`, for the fixed numbers; the velocities read at `V` (`velIn`,
`boostVel`): SA-5, IMPORT reduced to SR-1's anchors (HINT msg_609; O-MERGE OBSERVED); **A3-M with
the fixed numbers (`hA3M` on a line and in every direction): UNTRACED, gap D-2**, a hypothesis of
the momentum conjuncts; (c) and the variable's conjuncts sit under it and use it only at `V = 0`
(`ce_l3_without_A3M` states them without it); `h = E₀ γ(w)`: the fixed numbers fixed in S's
units, a hypothesis of (c) and of the variable's conjuncts only (the energy `E₀ γ`: DERIVED in
SR-1, `energy_function`); the variable's momentum `χ E₀ γ(w′) w′`: SA-5 with A3-M as SR-1
carries it (IMPORT reduced; A3-M UNTRACED, gap D-2), as `variable_every_direction` says. -/
theorem fixed_number_balance_kept_iff_nothing_exchanged {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (κ χ : ℝ) (hκ : 0 < κ) (hχ : χ ≠ 0) (h : ι → ℝ) (h' : ι' → ℝ)
    (hE : ∑ i, h i = ∑ j, h' j) :
    -- on a line
    (∀ (w : ι → ℝ) (w' : ι' → ℝ) (p : ℝ → ι → ℝ) (p' : ℝ → ι' → ℝ),
      (∀ i, κ * w i ^ 2 < 1) → (∀ j, κ * w' j ^ 2 < 1) →
      -- A3-M with the fixed numbers (UNTRACED): each body's momentum is its fixed number times its
      -- velocity as read at V
      (∀ V : ℝ, κ * V ^ 2 < 1 → (∀ i, p V i = χ * h i * velIn κ V (w i)) ∧
        ∀ j, p' V j = χ * h' j * velIn κ V (w' j)) →
      ∑ i, p 0 i = ∑ j, p' 0 j →
      -- (a)
      (∀ V : ℝ, κ * V ^ 2 < 1 →
        ∑ i, p V i - ∑ j, p' V j = χ * κ * V * (1 - κ * V ^ 2) *
          (∑ i, h i * w i ^ 2 / (1 - κ * w i * V) - ∑ j, h' j * w' j ^ 2 / (1 - κ * w' j * V))) ∧
      -- (b)
      (∀ V₁ V₂ : ℝ, V₁ < V₂ → κ * V₁ ^ 2 < 1 → κ * V₂ ^ 2 < 1 →
        ((∀ V ∈ Set.Ioo V₁ V₂, ∑ i, p V i - ∑ j, p' V j = 0) ↔
          ∀ u : ℝ, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
            ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j)) ∧
      ((∀ V : ℝ, κ * V ^ 2 < 1 → ∑ i, p V i - ∑ j, p' V j = 0) ↔
        ∀ u : ℝ, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
          ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) ∧
      -- (c)
      (∀ (E₀ : ι → ℝ) (E₀' : ι' → ℝ), (∀ i, h i = E₀ i * gam κ (w i)) →
        (∀ j, h' j = E₀' j * gam κ (w' j)) → ∀ V : ℝ, κ * V ^ 2 < 1 →
        ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i =
            (gam κ V - 1) * ∑ i, h i - gam κ V * V * (κ * ∑ i, h i * w i) ∧
          ∑ j, E₀' j * gam κ (velIn κ V (w' j)) - ∑ j, h' j =
            (gam κ V - 1) * ∑ i, h i - gam κ V * V * (κ * ∑ i, h i * w i) ∧
          (∑ i, h i * w i = 0 →
            ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i =
                (∑ i, h i) * (Real.exp (Real.log (gam κ V)) - 1) ∧
              (0 < ∑ i, h i → V ≠ 0 → 0 < ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i))) ∧
      -- (e)
      (¬ (∀ u : ℝ, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
            ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) →
        3 ≤ (Finset.univ.image w ∪ Finset.univ.image w').card ∧
        ∀ Z : Finset ℝ, (∀ V ∈ Z, κ * V ^ 2 < 1 ∧ V ≠ 0 ∧ ∑ i, p V i - ∑ j, p' V j = 0) →
          Z.card ≤ (Finset.univ.image w ∪ Finset.univ.image w').card - 3) ∧
      -- the variable on a line (`balance_kept_in_every_frame`)
      (∀ (E₀ : ι → ℝ) (E₀' : ι' → ℝ), (∀ i, h i = E₀ i * gam κ (w i)) →
        (∀ j, h' j = E₀' j * gam κ (w' j)) → ∀ V : ℝ, κ * V ^ 2 < 1 →
        ∑ i, E₀ i * gam κ (velIn κ V (w i)) = ∑ j, E₀' j * gam κ (velIn κ V (w' j)) ∧
        ∑ i, χ * (E₀ i * gam κ (velIn κ V (w i))) * velIn κ V (w i) =
          ∑ j, χ * (E₀' j * gam κ (velIn κ V (w' j))) * velIn κ V (w' j))) ∧
    -- in every real inner-product space of velocities
    (∀ (w : ι → E) (w' : ι' → E) (p : E → ι → E) (p' : E → ι' → E),
      (∀ i, κ * ‖w i‖ ^ 2 < 1) → (∀ j, κ * ‖w' j‖ ^ 2 < 1) →
      -- A3-M with the fixed numbers (UNTRACED): each body's momentum is its fixed number times its
      -- velocity as read at V
      (∀ V : E, κ * ‖V‖ ^ 2 < 1 → (∀ i, p V i = (χ * h i) • boostVel κ V (w i)) ∧
        ∀ j, p' V j = (χ * h' j) • boostVel κ V (w' j)) →
      ∑ i, p 0 i = ∑ j, p' 0 j →
      -- (d) the defect in every direction
      (∀ V : E, κ * ‖V‖ ^ 2 < 1 →
        ∑ i, p V i - ∑ j, p' V j = (χ / gam κ ‖V‖) •
          (∑ i, (h i * (κ * inner ℝ V (w i) / (1 - κ * inner ℝ V (w i)))) • boostNum κ V (w i) -
            ∑ j, (h' j * (κ * inner ℝ V (w' j) / (1 - κ * inner ℝ V (w' j)))) •
              boostNum κ V (w' j))) ∧
      -- (d) its component along every unit direction: (a) with the components
      (∀ n : E, ‖n‖ = 1 → ∀ v : ℝ, κ * v ^ 2 < 1 →
        inner ℝ n (∑ i, p (v • n) i - ∑ j, p' (v • n) j) = χ * κ * v * (1 - κ * v ^ 2) *
          (∑ i, h i * inner ℝ n (w i) ^ 2 / (1 - κ * inner ℝ n (w i) * v) -
            ∑ j, h' j * inner ℝ n (w' j) ^ 2 / (1 - κ * inner ℝ n (w' j) * v))) ∧
      -- (b) along every direction that separates the velocities
      (∀ n : E, ‖n‖ = 1 → Set.InjOn (fun u => inner ℝ n u) (Set.range w ∪ Set.range w') →
        ∀ v₁ v₂ : ℝ, v₁ < v₂ → κ * v₁ ^ 2 < 1 → κ * v₂ ^ 2 < 1 →
        ((∀ v ∈ Set.Ioo v₁ v₂, ∑ i, p (v • n) i - ∑ j, p' (v • n) j = 0) ↔
          ∀ u : E, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
            ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j)) ∧
      -- such a direction, whenever velocities differ
      ((∃ u ∈ Set.range w ∪ Set.range w', ∃ u' ∈ Set.range w ∪ Set.range w', u ≠ u') →
        ∃ n : E, ‖n‖ = 1 ∧ Set.InjOn (fun u => inner ℝ n u) (Set.range w ∪ Set.range w')) ∧
      -- (b) every relative velocity in every direction
      ((∀ V : E, κ * ‖V‖ ^ 2 < 1 → ∑ i, p V i - ∑ j, p' V j = 0) ↔
        ∀ u : E, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
          ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) ∧
      -- (e) along every direction that separates the velocities
      (∀ n : E, ‖n‖ = 1 → Set.InjOn (fun u => inner ℝ n u) (Set.range w ∪ Set.range w') →
        ¬ (∀ u : E, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
            ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) →
        3 ≤ (Finset.univ.image w ∪ Finset.univ.image w').card ∧
        ∀ Z : Finset ℝ, (∀ v ∈ Z, κ * v ^ 2 < 1 ∧ v ≠ 0 ∧
            ∑ i, p (v • n) i - ∑ j, p' (v • n) j = 0) →
          Z.card ≤ (Finset.univ.image w ∪ Finset.univ.image w').card - 3) ∧
      -- (c) in every direction
      (∀ (E₀ : ι → ℝ) (E₀' : ι' → ℝ), (∀ i, h i = E₀ i * gam κ ‖w i‖) →
        (∀ j, h' j = E₀' j * gam κ ‖w' j‖) → ∀ V : E, κ * ‖V‖ ^ 2 < 1 →
        ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i =
            (gam κ ‖V‖ - 1) * ∑ i, h i - gam κ ‖V‖ * (κ * inner ℝ V (∑ i, h i • w i)) ∧
          ∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ - ∑ j, h' j =
            (gam κ ‖V‖ - 1) * ∑ i, h i - gam κ ‖V‖ * (κ * inner ℝ V (∑ i, h i • w i)) ∧
          (∑ i, h i • w i = 0 →
            ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i =
                (∑ i, h i) * (Real.exp (Real.log (gam κ ‖V‖)) - 1) ∧
              (0 < ∑ i, h i → V ≠ 0 →
                0 < ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i))) ∧
      -- the variable in every direction
      (∀ (E₀ : ι → ℝ) (E₀' : ι' → ℝ), (∀ i, h i = E₀ i * gam κ ‖w i‖) →
        (∀ j, h' j = E₀' j * gam κ ‖w' j‖) → ∀ V : E, κ * ‖V‖ ^ 2 < 1 →
        ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ = ∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ ∧
        ∑ i, (χ * (E₀ i * gam κ ‖boostVel κ V (w i)‖)) • boostVel κ V (w i) =
          ∑ j, (χ * (E₀' j * gam κ ‖boostVel κ V (w' j)‖)) • boostVel κ V (w' j))) ∧
    -- without A3-M: each body's momentum held as one vector for every observer
    (∀ (p : E → ι → E) (p' : E → ι' → E), (∀ V i, p V i = p 0 i) → (∀ V j, p' V j = p' 0 j) →
      ∑ i, p 0 i = ∑ j, p' 0 j → ∀ V : E, ∑ i, p V i - ∑ j, p' V j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  -- on a line
  · intro w w' p p' hw hw' hA3M hP0
    have hp : ∀ V : ℝ, κ * V ^ 2 < 1 → ∑ i, p V i - ∑ j, p' V j =
        ∑ i, χ * h i * velIn κ V (w i) - ∑ j, χ * h' j * velIn κ V (w' j) := by
      intro V hV
      rw [Finset.sum_congr rfl (fun i _ => (hA3M V hV).1 i),
        Finset.sum_congr rfl (fun j _ => (hA3M V hV).2 j)]
    have hPb : ∑ i, h i * w i = ∑ j, h' j * w' j := by
      have e := hP0
      have h0 : κ * (0 : ℝ) ^ 2 < 1 := by simp
      rw [Finset.sum_congr rfl (fun i _ => (hA3M 0 h0).1 i),
        Finset.sum_congr rfl (fun j _ => (hA3M 0 h0).2 j)] at e
      simp only [velIn_zero, mul_assoc, ← Finset.mul_sum] at e
      exact mul_left_cancel₀ hχ e
    obtain ⟨hb, hball, hcount⟩ := line_kept_iff_and_speeds κ χ hκ hχ h h' w w' hw hw' hE hPb
    have hIoo : ∀ V₁ V₂ : ℝ, κ * V₁ ^ 2 < 1 → κ * V₂ ^ 2 < 1 → ∀ V ∈ Set.Ioo V₁ V₂,
        κ * V ^ 2 < 1 := by
      intro V₁ V₂ h1 h2 V hV
      obtain ⟨hV1, hV2⟩ := hV
      rcases le_total 0 V with h0 | h0
      · nlinarith
      · nlinarith
    refine ⟨fun V hV => ?_, fun V₁ V₂ h12 h1 h2 => ?_, ?_, fun E₀ E₀' hfix hfix' V hV => ?_,
      fun hn => ?_, fun E₀ E₀' hfix hfix' V hV => ?_⟩
    · rw [hp V hV]
      exact defect_line κ χ hκ h h' w w' hw hw' hE hPb V hV
    · rw [← hb V₁ V₂ h12 h1 h2]
      constructor
      · intro hz V hV
        rw [← hp V (hIoo V₁ V₂ h1 h2 V hV)]
        exact hz V hV
      · intro hz V hV
        rw [hp V (hIoo V₁ V₂ h1 h2 V hV)]
        exact hz V hV
    · rw [← hball]
      constructor
      · intro hz V hV
        rw [← hp V hV]
        exact hz V hV
      · intro hz V hV
        rw [hp V hV]
        exact hz V hV
    · refine ⟨energies_line hκ h E₀ w hw hfix V hV, ?_, fun hP0' => ?_⟩
      · rw [energies_line hκ h' E₀' w' hw' hfix' V hV, ← hE, ← hPb]
      · have e := energies_line hκ h E₀ w hw hfix V hV
        rw [hP0', mul_zero, mul_zero, sub_zero] at e
        have hg := gam_pos hV
        refine ⟨by rw [e, Real.exp_log hg]; ring, fun hH hV0 => ?_⟩
        rw [e]
        exact mul_pos (by linarith [one_lt_gam hκ hV hV0]) hH
    · obtain ⟨h3, hZ⟩ := hcount hn
      refine ⟨h3, fun Z hZ' => hZ Z (fun V hV => ?_)⟩
      obtain ⟨hVr, hV0, hVz⟩ := hZ' V hV
      exact ⟨hVr, hV0, by rw [← hp V hVr]; exact hVz⟩
    · have hE' : ∑ i, E₀ i * gam κ (w i) = ∑ j, E₀' j * gam κ (w' j) := by
        simp only [← hfix, ← hfix', hE]
      have hP' : ∑ i, χ * (E₀ i * gam κ (w i)) * w i = ∑ j, χ * (E₀' j * gam κ (w' j)) * w' j := by
        simp only [← hfix, ← hfix', mul_assoc, ← Finset.mul_sum, hPb]
      exact balance_kept_in_every_frame κ χ V hκ hχ hV E₀ w E₀' w' hw hw' hE' hP'
  -- in every real inner-product space
  · intro w w' p p' hw hw' hA3M hP0
    have hκ0 : (0 : ℝ) ≤ κ := hκ.le
    have hp : ∀ V : E, κ * ‖V‖ ^ 2 < 1 → ∑ i, p V i - ∑ j, p' V j =
        ∑ i, (χ * h i) • boostVel κ V (w i) - ∑ j, (χ * h' j) • boostVel κ V (w' j) := by
      intro V hV
      rw [Finset.sum_congr rfl (fun i _ => (hA3M V hV).1 i),
        Finset.sum_congr rfl (fun j _ => (hA3M V hV).2 j)]
    have hPv : ∑ i, h i • w i = ∑ j, h' j • w' j := by
      have h0 : κ * ‖(0 : E)‖ ^ 2 < 1 := by simp
      have e := hP0
      rw [Finset.sum_congr rfl (fun i _ => (hA3M 0 h0).1 i),
        Finset.sum_congr rfl (fun j _ => (hA3M 0 h0).2 j)] at e
      simp only [boostVel_zero, ← smul_smul, ← Finset.smul_sum] at e
      exact smul_right_injective E hχ e
    have hrange : ∀ (n : E), ‖n‖ = 1 → ∀ v : ℝ, κ * ‖v • n‖ ^ 2 = κ * v ^ 2 := by
      intro n hn v
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    -- the components along a unit direction
    have hcomp : ∀ n : E, ‖n‖ = 1 → ∀ v : ℝ, κ * v ^ 2 < 1 →
        inner ℝ n (∑ i, p (v • n) i - ∑ j, p' (v • n) j) =
          ∑ i, χ * h i * velIn κ v (inner ℝ n (w i)) -
            ∑ j, χ * h' j * velIn κ v (inner ℝ n (w' j)) := by
      intro n hn v hv
      rw [hp (v • n) (by rw [hrange n hn v]; exact hv)]
      exact component_defect hκ0 χ h h' w w' hw hw' hn hv
    have hcr : ∀ n : E, ‖n‖ = 1 → (∀ i, κ * inner ℝ n (w i) ^ 2 < 1) ∧
        (∀ j, κ * inner ℝ n (w' j) ^ 2 < 1) ∧
        ∑ i, h i * inner ℝ n (w i) = ∑ j, h' j * inner ℝ n (w' j) := by
      intro n hn
      refine ⟨fun i => component_in_range hκ0 hn (hw i), fun j => component_in_range hκ0 hn (hw' j),
        ?_⟩
      have e := congrArg (fun x => inner ℝ n x) hPv
      simp only [inner_sum, inner_smul_right] at e
      exact e
    -- nothing exchanged, velocity by velocity: the defect is zero at every relative velocity
    have hzero : (∀ u : E, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
        ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) →
        ∀ V : E, κ * ‖V‖ ^ 2 < 1 → ∑ i, p V i - ∑ j, p' V j = 0 := by
      intro hA V hV
      rw [hp V hV, sub_eq_zero]
      refine ext_inner_left ℝ (fun x => ?_)
      have e := (agree_iff_every_test h h' w w').mp hA (fun u => χ * inner ℝ x (boostVel κ V u))
      simp only [inner_sum, inner_smul_right]
      convert e using 2 <;> ring
    -- along a separating direction, the line results for the components
    have hsep : ∀ n : E, ‖n‖ = 1 → Set.InjOn (fun u => inner ℝ n u) (Set.range w ∪ Set.range w') →
        ((∀ c : ℝ, ∑ i ∈ Finset.univ.filter (fun i => inner ℝ n (w i) = c), h i =
            ∑ j ∈ Finset.univ.filter (fun j => inner ℝ n (w' j) = c), h' j) ↔
          ∀ u : E, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
            ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) := by
      intro n _ hinj
      exact agree_map h h' w w' (fun u => inner ℝ n u) hinj
    have hb : ∀ n : E, ‖n‖ = 1 → Set.InjOn (fun u => inner ℝ n u) (Set.range w ∪ Set.range w') →
        ∀ v₁ v₂ : ℝ, v₁ < v₂ → κ * v₁ ^ 2 < 1 → κ * v₂ ^ 2 < 1 →
        ((∀ v ∈ Set.Ioo v₁ v₂, ∑ i, p (v • n) i - ∑ j, p' (v • n) j = 0) ↔
          ∀ u : E, ∑ i ∈ Finset.univ.filter (fun i => w i = u), h i =
            ∑ j ∈ Finset.univ.filter (fun j => w' j = u), h' j) := by
      intro n hn hinj v₁ v₂ h12 h1 h2
      obtain ⟨hcw, hcw', hcP⟩ := hcr n hn
      have hIoo : ∀ v ∈ Set.Ioo v₁ v₂, κ * v ^ 2 < 1 := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := hv
        rcases le_total 0 v with h0 | h0
        · nlinarith
        · nlinarith
      refine ⟨fun hz => ?_,
        fun hA v hv => hzero hA (v • n) (by rw [hrange n hn v]; exact hIoo v hv)⟩
      rw [← hsep n hn hinj]
      refine ((line_kept_iff_and_speeds κ χ hκ hχ h h' (fun i => inner ℝ n (w i))
        (fun j => inner ℝ n (w' j))
        hcw hcw' hE hcP).1 v₁ v₂ h12 h1 h2).mp (fun v hv => ?_)
      rw [← hcomp n hn v (hIoo v hv), hz v hv, inner_zero_right]
    have hexist : (∃ u ∈ Set.range w ∪ Set.range w', ∃ u' ∈ Set.range w ∪ Set.range w', u ≠ u') →
        ∃ n : E, ‖n‖ = 1 ∧ Set.InjOn (fun u => inner ℝ n u) (Set.range w ∪ Set.range w') := by
      intro hT
      have hcoe : ((Finset.univ.image w ∪ Finset.univ.image w' : Finset E) : Set E) =
          Set.range w ∪ Set.range w' := by
        simp [Finset.coe_union, Finset.coe_image, Set.image_univ]
      obtain ⟨u, hu, u', hu', huu⟩ := hT
      rw [← hcoe] at hu hu' ⊢
      exact exists_separating _ ⟨u, hu, u', hu', huu⟩
    refine ⟨fun V hV => ?_, fun n hn v hv => ?_, hb, hexist, ⟨fun hz => ?_, hzero⟩,
      fun n hn hinj hnA => ?_, fun E₀ E₀' hfix hfix' V hV => ?_, fun E₀ E₀' hfix hfix' V hV => ?_⟩
    · rw [hp V hV]
      exact defect_every_direction hκ0 χ h h' w w' hw hw' hE hPv V hV
    · obtain ⟨hcw, hcw', hcP⟩ := hcr n hn
      rw [hcomp n hn v hv]
      exact defect_line κ χ hκ h h' _ _ hcw hcw' hE hcP v hv
    · -- every relative velocity
      by_cases hT : ∃ u ∈ Set.range w ∪ Set.range w', ∃ u' ∈ Set.range w ∪ Set.range w', u ≠ u'
      · obtain ⟨n, hn, hinj⟩ := hexist hT
        have hr : κ * (1 / (κ + 1)) ^ 2 < 1 := by
          rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
          nlinarith
        have hr' : κ * (-(1 / (κ + 1))) ^ 2 < 1 := by rwa [neg_sq]
        have hlt : -(1 / (κ + 1)) < 1 / (κ + 1) := by
          have : 0 < 1 / (κ + 1) := by positivity
          linarith
        refine (hb n hn hinj _ _ hlt hr' hr).mp (fun v hv => hz (v • n) ?_)
        rw [hrange n hn v]
        obtain ⟨hv1, hv2⟩ := hv
        rcases le_total 0 v with h0 | h0
        · nlinarith
        · nlinarith
      · -- all velocities are the same
        rw [agree_iff_every_test h h' w w']
        intro F
        by_cases hne : (Set.range w ∪ Set.range w').Nonempty
        · obtain ⟨u₀, hu₀⟩ := hne
          have hall : ∀ u ∈ Set.range w ∪ Set.range w', u = u₀ := by
            intro u hu
            by_contra hne'
            exact hT ⟨u, hu, u₀, hu₀, hne'⟩
          have e1 : ∑ i, h i * F (w i) = (∑ i, h i) * F u₀ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by rw [hall (w i) (Or.inl ⟨i, rfl⟩)])
          have e2 : ∑ j, h' j * F (w' j) = (∑ j, h' j) * F u₀ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun j _ => by rw [hall (w' j) (Or.inr ⟨j, rfl⟩)])
          rw [e1, e2, hE]
        · have h1 : IsEmpty ι := ⟨fun i => hne ⟨w i, Or.inl ⟨i, rfl⟩⟩⟩
          have h2 : IsEmpty ι' := ⟨fun j => hne ⟨w' j, Or.inr ⟨j, rfl⟩⟩⟩
          simp
    · -- (e) along a separating direction
      obtain ⟨hcw, hcw', hcP⟩ := hcr n hn
      have hnc : ¬ (∀ c : ℝ, ∑ i ∈ Finset.univ.filter (fun i => inner ℝ n (w i) = c), h i =
          ∑ j ∈ Finset.univ.filter (fun j => inner ℝ n (w' j) = c), h' j) :=
        fun hc => hnA ((hsep n hn hinj).mp hc)
      obtain ⟨h3, hZ⟩ := (line_kept_iff_and_speeds κ χ hκ hχ h h' (fun i => inner ℝ n (w i))
        (fun j => inner ℝ n (w' j)) hcw hcw' hE hcP).2.2 hnc
      have hK : (Finset.univ.image (fun i => inner ℝ n (w i)) ∪
          Finset.univ.image (fun j => inner ℝ n (w' j))).card =
          (Finset.univ.image w ∪ Finset.univ.image w').card := by
        have e : Finset.univ.image (fun i => inner ℝ n (w i)) ∪
            Finset.univ.image (fun j => inner ℝ n (w' j)) =
            (Finset.univ.image w ∪ Finset.univ.image w').image (fun u => inner ℝ n u) := by
          rw [Finset.image_union, Finset.image_image, Finset.image_image]
          rfl
        rw [e]
        refine Finset.card_image_of_injOn ?_
        have hcoe : ((Finset.univ.image w ∪ Finset.univ.image w' : Finset E) : Set E) =
            Set.range w ∪ Set.range w' := by
          simp [Finset.coe_union, Finset.coe_image, Set.image_univ]
        rw [hcoe]
        exact hinj
      rw [hK] at h3 hZ
      refine ⟨h3, fun Z hZ' => hZ Z (fun v hv => ?_)⟩
      obtain ⟨hvr, hv0, hvz⟩ := hZ' v hv
      refine ⟨hvr, hv0, ?_⟩
      rw [← hcomp n hn v hvr, hvz, inner_zero_right]
    · -- (c) the energies
      have hPv' : ∑ j, h' j • w' j = ∑ i, h i • w i := hPv.symm
      refine ⟨energies_every_direction hκ0 h E₀ w hw hfix V hV, ?_, fun hP0' => ?_⟩
      · rw [energies_every_direction hκ0 h' E₀' w' hw' hfix' V hV, hPv', ← hE]
      · have e := energies_every_direction hκ0 h E₀ w hw hfix V hV
        rw [hP0', inner_zero_right, mul_zero, mul_zero, sub_zero] at e
        obtain ⟨hg, -, -⟩ := gamma_facts hV
        refine ⟨by rw [e, Real.exp_log hg]; ring, fun hH hV0 => ?_⟩
        rw [e]
        have hV2 : κ * ‖V‖ ^ 2 < 1 := hV
        have hn0 : ‖V‖ ≠ 0 := norm_ne_zero_iff.mpr hV0
        exact mul_pos (by linarith [one_lt_gam hκ hV2 hn0]) hH
    · -- the variable in every direction
      have hE' : ∑ i, E₀ i * gam κ ‖w i‖ = ∑ j, E₀' j * gam κ ‖w' j‖ := by
        simp only [← hfix, ← hfix', hE]
      have hP' : ∑ i, (χ * (E₀ i * gam κ ‖w i‖)) • w i =
          ∑ j, (χ * (E₀' j * gam κ ‖w' j‖)) • w' j := by
        simp only [← hfix, ← hfix', ← smul_smul, ← Finset.smul_sum, hPv]
      exact variable_every_direction hκ0 χ E₀ E₀' w w' hw hw' hE' hP' hχ V hV
  -- without A3-M
  · intro p p' hc hc' h0 V
    simp only [hc V, hc' V]
    rw [h0, sub_self]

/-! ## 2a. Three stronger forms, added after the independent review (REV-11B, R11B-07, R11B-09,
R11B-12)

Added by LEAN-FIX-11 on 4 December 2026, after the existing declarations, so that the lines the
documents link move as little as possible. No existing name and no existing statement is changed.

* `cycle_sign_every` extends CE-L2 (ii): the sign of the cycle's return for every sign of `σε`.
* `light_cycles_suffice` extends CE-L2 (iii): the light cycles between two stores alone decide it.
* `ce_l3_without_A3M` extends CE-L3: (c) and the variable's conjuncts with no A3-M with the fixed
  numbers, and "before and after alike" exactly when the bodies' momentum balance on `S` holds; with
  its steps `energies_and_variable_line`, `energies_and_variable_every_direction`,
  `energies_alike_iff_balance_line`, `small_factor` and
  `energies_alike_iff_balance_every_direction`. -/

/-- **CE-L2 (ii) for every sign: the cycle's return has the sign of `σε` exactly when the integral
of f · dr is not zero** (CE_I Theorem CE-I-F, Step 5; REV-11B, R11B-07).

For every real inner-product space `E` of places, every setting, every clock rate `f` of the place,
every path with the clock step, every probe and every light as in (0) and (ii) of
`constant_runs_a_machine_that_creates_energy`, and every scale `σ`: if `σε > 0`, the return of the
probe-and-light cycle converted at the one scale `σ` is positive exactly when
`y = fdrIntegral` (the integral of f · dr from `a` to `b`) is not zero; if `σε < 0`, it is negative
exactly when `y ≠ 0`. With `σ > 0` and `ε < 0`, the cycle run with the light's energy taken
negative, it is negative exactly when `y ≠ 0`.

It extends conjunct (ii) of `constant_runs_a_machine_that_creates_energy`, which gives the sign for
`σ > 0` and `ε > 0` only; it is proved from that conjunct's value of the return,
`σε(y − 1 + e^(−y))`, and `cycle_return_sign`.

Hypotheses and labels: as (0) and (ii) of that theorem (the clock step DERIVED,
`clockStep_from_conservation`; the light's hypotheses A3.1 and A3.2 with the class, DEFINITION;
the path's derivative, positivity and continuity mathematics); `σ` the object tested (comparison
side), quantified and never assumed.

Class: every space of places, every clock rate of a still arrangement (N bodies of arbitrary shape;
none is named), every path, probe, light and scale. No hypothesis names a region named by `L`; there
is no difference between inside and outside `L`. GENERAL under G3. Which of Einstein's objects it
tests: his one fixed number, held at one scale. Gate: G1 (C-F), Document 3, circumstance (i), a
force between places (CE_I section 7); G2 not given by (ii) (it asks `σ > 0`, `ε > 0`), which it
calls; G3 GENERAL; G4 pass; G5 pass (it answers no objection); G6 it adds to (ii) and weakens
nothing; G7 needed: without it the docstring's sentence on the cycle run backwards has no Lean
statement; G8 N; G9 the physics proof of CE-L2 (`CircumstancesCounterexamples.md`, first
section): no new physics proof. -/
theorem cycle_sign_every (S : Setting) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (x x' : ℝ → E) (a b : ℝ)
    (hx : ∀ s ∈ Set.uIcc a b, HasDerivAt x (x' s) s)
    (hstep : ∀ s ∈ Set.uIcc a b, HasFDerivAt f ((1 / S.c ^ 2) • g (x s)) (x s))
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < f (x s))
    (hk : ContinuousOn (fun s => g (x s) (x' s) / (S.c ^ 2 * f (x s))) (Set.uIcc a b))
    (μ ε Eb : ℝ) (z : ℝ → E) (Eℓ : ℝ → ℝ) (Mℓ : ℝ → ℝ → ℝ) (I : Set ℝ) (t₀ t₁ : ℝ)
    (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) (hz₀ : z t₀ = x a) (hz₁ : z t₁ = x b) (hε : Eℓ t₀ = ε)
    (hEb : Eℓ t₁ = Eb) (hcons : ∀ t ∈ I, ∀ q : ℝ, Mℓ t q = Mℓ t₀ q)
    (hentry : ∀ t ∈ I, HasDerivAt (Mℓ t) (Eℓ t * f (z t)) 0) (σ : ℝ) :
    (0 < σ * ε → (0 < probeLightCycle S.c (fun _ => σ) f g x x' a b μ ε Eb ↔
        fdrIntegral S.c f g x x' a b ≠ 0)) ∧
    (σ * ε < 0 → (probeLightCycle S.c (fun _ => σ) f g x x' a b μ ε Eb < 0 ↔
        fdrIntegral S.c f g x x' a b ≠ 0)) := by
  obtain ⟨h0, -⟩ := constant_runs_a_machine_that_creates_energy (ι := Unit) S f
  obtain ⟨-, -, hσ, -, -⟩ :=
    (h0 g x x' a b hx hstep hpos hk μ ε Eb z Eℓ Mℓ I t₀ t₁ ht₀ ht₁ hz₀ hz₁ hε hEb hcons hentry).2
  have hcyc := (hσ σ).2.2.2
  have hg := cycle_return_sign (fdrIntegral S.c f g x x' a b)
  rw [hcyc]
  refine ⟨fun hse => ⟨fun h hy0 => ?_, fun hy => ?_⟩, fun hse => ⟨fun h hy0 => ?_, fun hy => ?_⟩⟩
  · rw [hg.2 hy0, mul_zero] at h
    exact lt_irrefl 0 h
  · exact mul_pos hse (hg.1 hy)
  · rw [hg.2 hy0, mul_zero] at h
    exact lt_irrefl 0 h
  · exact mul_neg_of_neg_of_pos hse (hg.1 hy)

/-- **CE-L2 (iii): the light cycles between two stores alone decide it** (CE_I Theorem CE-I-C;
REV-11B, R11B-09).

For every index type of stores, every finite set `s`, every energy factor `e ≠ 0` on `s` and every
conversion `c`: `c` closes every light cycle between two distinct stores of `s` (for the light sent
from `b` to `a`, with `e_a E_a = e_b E_b`, the account `c_a E_a − c_b E_b` is zero) exactly when it
closes every pattern with `Σ e·E = 0`, exactly when `c/e` is the same for every store of `s`.

It extends the first conjunct of (iii) of `constant_runs_a_machine_that_creates_energy` (every
pattern, exactly when `c/e` is the same on `s`), which it calls (`cycles_close_iff_ratio_const`),
by the equivalence with the light cycles alone.

Hypotheses and labels: `e a * Ea = e b * Eb`, the light's entry the same at both ends, P6
(DERIVED), as in the existing conjunct; `e` the energy factors (A3.2; bridge C2, IMPORT reduced,
for stores in motion); `c` the object tested (comparison side), quantified and never assumed;
`e ≠ 0` mathematics.

Class: every index type, every finite set, every energy factor, every conversion. GENERAL under G3.
Gate: G1 (C-F), Document 3, circumstance (i) (CE_I Theorem CE-I-C); G2 not given by (iii), which
it calls; G3 GENERAL; G4 pass (no place); G5 the objection "the cycle leaves out an energy of the
pattern of clocks and rulers" is answered by (iii), and this shows the light cycles alone already
decide it; G6 it adds to (iii) and weakens nothing; G7 needed: without it the docstring's
"the 'only if' through the light cycles alone" has no Lean statement; G8 N; G9 the physics proof
of CE-L2: no new physics proof. -/
theorem light_cycles_suffice {ι : Type*} (s : Finset ι) (e c : ι → ℝ) (he : ∀ i ∈ s, e i ≠ 0) :
    ((∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ Eb Ea : ℝ, e a * Ea = e b * Eb → c a * Ea - c b * Eb = 0) ↔
      ∀ En : ι → ℝ, ∑ i ∈ s, e i * En i = 0 → ∑ i ∈ s, c i * En i = 0) ∧
    ((∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ Eb Ea : ℝ, e a * Ea = e b * Eb → c a * Ea - c b * Eb = 0) ↔
      ∀ i ∈ s, ∀ l ∈ s, c i / e i = c l / e l) := by
  have hconst : (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ Eb Ea : ℝ, e a * Ea = e b * Eb →
      c a * Ea - c b * Eb = 0) ↔ ∀ i ∈ s, ∀ l ∈ s, c i / e i = c l / e l := by
    constructor
    · intro h i hi l hl
      by_cases hil : i = l
      · rw [hil]
      have e1 := h i hi l hl hil (e i) (e l) (mul_comm _ _)
      rw [div_eq_div_iff (he i hi) (he l hl)]
      linarith
    · intro h a ha b hb _ Eb Ea hE
      have h1 : c a * Ea = c a / e a * (e a * Ea) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (he a ha)]
      have h2 : c b * Eb = c b / e b * (e b * Eb) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (he b hb)]
      rw [h1, h2, h a ha b hb, hE, sub_self]
  exact ⟨hconst.trans (cycles_close_iff_ratio_const s e c he).1.symm, hconst⟩

/-- A step of `ce_l3_without_A3M`, on a line, with no A3-M with the fixed numbers: each side's
energies read at `V` minus its fixed numbers need no momentum hypothesis; where `Σ h w = 0` they
are `H(e^(ln γ_V) − 1)`, positive for `V ≠ 0` when `H > 0`; "before and after alike" and the
variable's two balances need only the bodies' momentum balance on `S`, `Σ h w = Σ h′ w′`
(mathematics, with `energies_line` and `balance_kept_in_every_frame`). -/
theorem energies_and_variable_line {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (κ χ : ℝ) (hκ : 0 < κ) (hχ : χ ≠ 0) (h : ι → ℝ) (h' : ι' → ℝ)
    (hE : ∑ i, h i = ∑ j, h' j) (w : ι → ℝ) (w' : ι' → ℝ)
    (hw : ∀ i, κ * w i ^ 2 < 1) (hw' : ∀ j, κ * w' j ^ 2 < 1)
    (E₀ : ι → ℝ) (E₀' : ι' → ℝ) (hfix : ∀ i, h i = E₀ i * gam κ (w i))
    (hfix' : ∀ j, h' j = E₀' j * gam κ (w' j)) (V : ℝ) (hV : κ * V ^ 2 < 1) :
    (∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i =
        (gam κ V - 1) * ∑ i, h i - gam κ V * V * (κ * ∑ i, h i * w i)) ∧
    (∑ j, E₀' j * gam κ (velIn κ V (w' j)) - ∑ j, h' j =
        (gam κ V - 1) * ∑ j, h' j - gam κ V * V * (κ * ∑ j, h' j * w' j)) ∧
    (∑ i, h i * w i = 0 →
      ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i =
          (∑ i, h i) * (Real.exp (Real.log (gam κ V)) - 1) ∧
        (0 < ∑ i, h i → V ≠ 0 → 0 < ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i)) ∧
    (∑ i, h i * w i = ∑ j, h' j * w' j →
      (∑ j, E₀' j * gam κ (velIn κ V (w' j)) - ∑ j, h' j =
          (gam κ V - 1) * ∑ i, h i - gam κ V * V * (κ * ∑ i, h i * w i)) ∧
      ∑ i, E₀ i * gam κ (velIn κ V (w i)) = ∑ j, E₀' j * gam κ (velIn κ V (w' j)) ∧
      ∑ i, χ * (E₀ i * gam κ (velIn κ V (w i))) * velIn κ V (w i) =
        ∑ j, χ * (E₀' j * gam κ (velIn κ V (w' j))) * velIn κ V (w' j)) := by
  refine ⟨energies_line hκ h E₀ w hw hfix V hV, energies_line hκ h' E₀' w' hw' hfix' V hV,
    fun hP0 => ?_, fun hPb => ⟨?_, ?_⟩⟩
  · have e := energies_line hκ h E₀ w hw hfix V hV
    rw [hP0, mul_zero, mul_zero, sub_zero] at e
    have hg := gam_pos hV
    refine ⟨by rw [e, Real.exp_log hg]; ring, fun hH hV0 => ?_⟩
    rw [e]
    exact mul_pos (by linarith [one_lt_gam hκ hV hV0]) hH
  · rw [energies_line hκ h' E₀' w' hw' hfix' V hV, ← hE, ← hPb]
  · have hE' : ∑ i, E₀ i * gam κ (w i) = ∑ j, E₀' j * gam κ (w' j) := by
      simp only [← hfix, ← hfix', hE]
    have hP' : ∑ i, χ * (E₀ i * gam κ (w i)) * w i =
        ∑ j, χ * (E₀' j * gam κ (w' j)) * w' j := by
      simp only [← hfix, ← hfix', mul_assoc, ← Finset.mul_sum, hPb]
    exact balance_kept_in_every_frame κ χ V hκ hχ hV E₀ w E₀' w' hw hw' hE' hP'

/-- A step of `ce_l3_without_A3M`, in every real inner-product space of velocities, with no A3-M
with the fixed numbers: as `energies_and_variable_line`, with `boostVel` (mathematics, with
`energies_every_direction` and `variable_every_direction`). -/
theorem energies_and_variable_every_direction {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (κ χ : ℝ) (hκ : 0 < κ) (hχ : χ ≠ 0) (h : ι → ℝ) (h' : ι' → ℝ)
    (hE : ∑ i, h i = ∑ j, h' j) (w : ι → E) (w' : ι' → E)
    (hw : ∀ i, κ * ‖w i‖ ^ 2 < 1) (hw' : ∀ j, κ * ‖w' j‖ ^ 2 < 1)
    (E₀ : ι → ℝ) (E₀' : ι' → ℝ) (hfix : ∀ i, h i = E₀ i * gam κ ‖w i‖)
    (hfix' : ∀ j, h' j = E₀' j * gam κ ‖w' j‖) (V : E) (hV : κ * ‖V‖ ^ 2 < 1) :
    (∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i =
        (gam κ ‖V‖ - 1) * ∑ i, h i - gam κ ‖V‖ * (κ * inner ℝ V (∑ i, h i • w i))) ∧
    (∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ - ∑ j, h' j =
        (gam κ ‖V‖ - 1) * ∑ j, h' j - gam κ ‖V‖ * (κ * inner ℝ V (∑ j, h' j • w' j))) ∧
    (∑ i, h i • w i = 0 →
      ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i =
          (∑ i, h i) * (Real.exp (Real.log (gam κ ‖V‖)) - 1) ∧
        (0 < ∑ i, h i → V ≠ 0 → 0 < ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i)) ∧
    (∑ i, h i • w i = ∑ j, h' j • w' j →
      (∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ - ∑ j, h' j =
          (gam κ ‖V‖ - 1) * ∑ i, h i - gam κ ‖V‖ * (κ * inner ℝ V (∑ i, h i • w i))) ∧
      ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ = ∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ ∧
      ∑ i, (χ * (E₀ i * gam κ ‖boostVel κ V (w i)‖)) • boostVel κ V (w i) =
        ∑ j, (χ * (E₀' j * gam κ ‖boostVel κ V (w' j)‖)) • boostVel κ V (w' j)) := by
  have hκ0 : (0 : ℝ) ≤ κ := hκ.le
  refine ⟨energies_every_direction hκ0 h E₀ w hw hfix V hV,
    energies_every_direction hκ0 h' E₀' w' hw' hfix' V hV, fun hP0 => ?_, fun hPv => ⟨?_, ?_⟩⟩
  · have e := energies_every_direction hκ0 h E₀ w hw hfix V hV
    rw [hP0, inner_zero_right, mul_zero, mul_zero, sub_zero] at e
    obtain ⟨hg, -, -⟩ := gamma_facts hV
    refine ⟨by rw [e, Real.exp_log hg]; ring, fun hH hV0 => ?_⟩
    rw [e]
    have hn0 : ‖V‖ ≠ 0 := norm_ne_zero_iff.mpr hV0
    exact mul_pos (by linarith [one_lt_gam hκ hV hn0]) hH
  · rw [energies_every_direction hκ0 h' E₀' w' hw' hfix' V hV, ← hPv, ← hE]
  · have hE' : ∑ i, E₀ i * gam κ ‖w i‖ = ∑ j, E₀' j * gam κ ‖w' j‖ := by
      simp only [← hfix, ← hfix', hE]
    have hP' : ∑ i, (χ * (E₀ i * gam κ ‖w i‖)) • w i =
        ∑ j, (χ * (E₀' j * gam κ ‖w' j‖)) • w' j := by
      simp only [← hfix, ← hfix', ← smul_smul, ← Finset.smul_sum, hPv]
    exact variable_every_direction hκ0 χ E₀ E₀' w w' hw hw' hE' hP' hχ V hV

/-- A step of `ce_l3_without_A3M`, on a line, with no A3-M: with the energy balance `hE`, the
energies read at a nonzero relative velocity `V` below `C` minus the fixed numbers are the same
before and after exactly when the bodies' momentum balance on `S`, `Σ h w = Σ h′ w′`, holds
(mathematics, with `energies_line`). -/
theorem energies_alike_iff_balance_line {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (κ : ℝ) (hκ : 0 < κ) (h : ι → ℝ) (h' : ι' → ℝ)
    (hE : ∑ i, h i = ∑ j, h' j) (w : ι → ℝ) (w' : ι' → ℝ)
    (hw : ∀ i, κ * w i ^ 2 < 1) (hw' : ∀ j, κ * w' j ^ 2 < 1)
    (E₀ : ι → ℝ) (E₀' : ι' → ℝ) (hfix : ∀ i, h i = E₀ i * gam κ (w i))
    (hfix' : ∀ j, h' j = E₀' j * gam κ (w' j)) (V : ℝ) (hV : κ * V ^ 2 < 1) (hV0 : V ≠ 0) :
    (∑ j, E₀' j * gam κ (velIn κ V (w' j)) - ∑ j, h' j =
        ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i) ↔
      ∑ i, h i * w i = ∑ j, h' j * w' j := by
  rw [energies_line hκ h' E₀' w' hw' hfix' V hV, energies_line hκ h E₀ w hw hfix V hV, ← hE]
  have hne : gam κ V * V * κ ≠ 0 := mul_ne_zero (mul_ne_zero (gam_pos hV).ne' hV0) hκ.ne'
  constructor
  · intro e
    have e2 : gam κ V * V * κ * (∑ j, h' j * w' j) = gam κ V * V * κ * (∑ i, h i * w i) := by
      linear_combination -e
    exact (mul_left_cancel₀ hne e2).symm
  · intro e
    rw [e]

/-- A step: `x/(1 + x)² < 1` for every `x ≥ 0` (mathematics; it gives a relative velocity below `C`
along every direction in `energies_alike_iff_balance_every_direction`). -/
theorem small_factor (x : ℝ) (hx : 0 ≤ x) : (1 / (1 + x)) ^ 2 * x < 1 := by
  have h1 : 0 < (1 + x) ^ 2 := by positivity
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_lt_one h1]
  nlinarith

/-- A step of `ce_l3_without_A3M`, in every real inner-product space of velocities, with no A3-M:
with the energy balance `hE`, the energies read at every relative velocity below `C` in every
direction minus the fixed numbers are the same before and after exactly when the bodies' momentum
balance on `S`, `Σ h w = Σ h′ w′`, holds (mathematics, with `energies_every_direction`; the "only
if" at `V = s·D`, `D = Σ h w − Σ h′ w′`, `s = 1/(1 + κ|D|²)`). -/
theorem energies_alike_iff_balance_every_direction {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (κ : ℝ) (hκ : 0 < κ) (h : ι → ℝ) (h' : ι' → ℝ)
    (hE : ∑ i, h i = ∑ j, h' j) (w : ι → E) (w' : ι' → E)
    (hw : ∀ i, κ * ‖w i‖ ^ 2 < 1) (hw' : ∀ j, κ * ‖w' j‖ ^ 2 < 1)
    (E₀ : ι → ℝ) (E₀' : ι' → ℝ) (hfix : ∀ i, h i = E₀ i * gam κ ‖w i‖)
    (hfix' : ∀ j, h' j = E₀' j * gam κ ‖w' j‖) :
    (∀ V : E, κ * ‖V‖ ^ 2 < 1 →
      ∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ - ∑ j, h' j =
        ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i) ↔
      ∑ i, h i • w i = ∑ j, h' j • w' j := by
  have hκ0 : (0 : ℝ) ≤ κ := hκ.le
  have key : ∀ V : E, κ * ‖V‖ ^ 2 < 1 →
      (∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ - ∑ j, h' j) -
        (∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i) =
      gam κ ‖V‖ * κ * inner ℝ V (∑ i, h i • w i - ∑ j, h' j • w' j) := by
    intro V hV
    rw [energies_every_direction hκ0 h' E₀' w' hw' hfix' V hV,
      energies_every_direction hκ0 h E₀ w hw hfix V hV, ← hE, inner_sub_right]
    ring
  constructor
  · intro hall
    set D := ∑ i, h i • w i - ∑ j, h' j • w' j with hD
    set s : ℝ := 1 / (1 + κ * ‖D‖ ^ 2) with hs
    have hx : 0 ≤ κ * ‖D‖ ^ 2 := by positivity
    have hs0 : 0 < s := by rw [hs]; positivity
    have hV : κ * ‖s • D‖ ^ 2 < 1 := by
      have e : κ * ‖s • D‖ ^ 2 = s ^ 2 * (κ * ‖D‖ ^ 2) := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      rw [e, hs]
      exact small_factor _ hx
    have e1 := key (s • D) hV
    rw [hall (s • D) hV, sub_self] at e1
    have hg := (gamma_facts (κ := κ) hV).1
    have e2 : gam κ ‖s • D‖ * κ * (s * inner ℝ D D) = 0 := by
      rw [← real_inner_smul_left]
      exact e1.symm
    rcases mul_eq_zero.mp e2 with h1 | h1
    · exact absurd h1 (mul_ne_zero hg.ne' hκ.ne')
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hs0.ne'
      · have hD0 : D = 0 := inner_self_eq_zero.mp h2
        rw [hD] at hD0
        exact sub_eq_zero.mp hD0
  · intro hP V hV
    have e := key V hV
    rw [hP, sub_self, inner_zero_right, mul_zero] at e
    linarith

/-- **CE-L3 without A3-M: (c) and the variable's conjuncts with no A3-M with the fixed numbers, and
"before and after alike" exactly when the bodies' momentum balance on `S` holds** (CE_I M1.5;
REV-11B, R11B-12).

For any finite numbers of bodies before and after, every `κ > 0`, every unit `χ ≠ 0` and all fixed
numbers `h`, `h′` with the energy balance `Σ h = Σ h′` kept on `S`, with each fixed number fixed in
S's units (`h = E₀ γ(w)`), on a line and in every real inner-product space of velocities, for every
velocities below `C` and every relative velocity `V` below `C`:
* each side's energies read at `V` minus its fixed numbers are `(γ_V − 1)H − γ_V V κ Σ h w` (on a
  line; `γ_V κ ⟪V, Σ h w⟫` in every direction), with no momentum hypothesis; where `Σ h w = 0` they
  are `H(e^(ln γ_V) − 1)`, positive for `V ≠ 0` when `H > 0`;
* "before and after alike" holds at a nonzero `V` on a line, and at every `V` in every direction,
  exactly when `Σ h w = Σ h′ w′`, the bodies' momentum balance on `S`;
* with `Σ h w = Σ h′ w′`, the variable keeps both balances at every `V`.

It extends `fixed_number_balance_kept_iff_nothing_exchanged`: its conjuncts (c) (on a line and in
every direction) and the variable's conjuncts stand there under A3-M with the fixed numbers and the
momentum balance on `S`, which they use only at `V = 0`, for `Σ h w = Σ h′ w′`; here they stand
with no A3-M, and with the equivalence. Those conjuncts are its instances.

Hypotheses and labels: `κ` (C the unit of speed, registry 3.2); `χ` a unit (U-MOM); `h`, `h′` the
object tested (comparison side), quantified and never assumed; `hE`: A3.1 kept on the platform `S`
for the fixed numbers; `hfix`, `hfix'`: the fixed numbers fixed in S's units (a hypothesis; the
energy `E₀ γ`: DERIVED in SR-1, `energy_function`); `Σ h w = Σ h′ w′`: the bodies' momentum
balance on `S`, with `h` fixed in S's units the balance of `χ E₀ γ(w) w` (A3.4 on `S`; SR-1's
momentum, A3-M as SR-1 carries it, at `V = 0` only); the energy `E₀ γ` read at `V` and the
velocities read at `V` (`velIn`, `boostVel`): SA-5 (IMPORT reduced); the variable's momentum
`χ E₀ γ(w′) w′`: SA-5 with A3-M as SR-1 carries it (IMPORT reduced; A3-M UNTRACED, gap D-2). No
A3-M with the fixed numbers.

Class: any finite numbers of bodies, all fixed numbers, all velocities and relative velocities
below `C`, every direction, every real inner-product space, every unit. No hypothesis names a
region named by `L`; there is no difference between inside and outside `L`. GENERAL under G3.
Which of Einstein's objects it tests: his one fixed number for each body's energy. Gate: G1 (C-M),
Document 3, circumstance (i), relative motion (CE_I M1.5); G2 not given by
`fixed_number_balance_kept_iff_nothing_exchanged` (its (c) and the variable's conjuncts ask A3-M
with the fixed numbers); G3 GENERAL; G4 pass; G5 pass (it answers no objection); G6 its conjuncts
are at least as strong as (c) and the variable's conjuncts there, with no A3-M, and it adds the
equivalence; G7 needed: without it the energy result rests in Lean on A3-M (UNTRACED), which it
does not need; G8 N (with four steps and `small_factor`); G9 the physics proof of CE-L3
(`CircumstancesCounterexamples.md`, second section): no new physics proof. -/
theorem ce_l3_without_A3M {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (κ χ : ℝ) (hκ : 0 < κ) (hχ : χ ≠ 0) (h : ι → ℝ) (h' : ι' → ℝ)
    (hE : ∑ i, h i = ∑ j, h' j) :
    -- (c) and the variable, with no A3-M: on a line
    (∀ (w : ι → ℝ) (w' : ι' → ℝ) (E₀ : ι → ℝ) (E₀' : ι' → ℝ),
      (∀ i, κ * w i ^ 2 < 1) → (∀ j, κ * w' j ^ 2 < 1) →
      (∀ i, h i = E₀ i * gam κ (w i)) → (∀ j, h' j = E₀' j * gam κ (w' j)) →
      ∀ V : ℝ, κ * V ^ 2 < 1 →
        (∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i =
            (gam κ V - 1) * ∑ i, h i - gam κ V * V * (κ * ∑ i, h i * w i)) ∧
        (∑ j, E₀' j * gam κ (velIn κ V (w' j)) - ∑ j, h' j =
            (gam κ V - 1) * ∑ j, h' j - gam κ V * V * (κ * ∑ j, h' j * w' j)) ∧
        (∑ i, h i * w i = 0 →
          ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i =
              (∑ i, h i) * (Real.exp (Real.log (gam κ V)) - 1) ∧
            (0 < ∑ i, h i → V ≠ 0 → 0 < ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i)) ∧
        (V ≠ 0 → ((∑ j, E₀' j * gam κ (velIn κ V (w' j)) - ∑ j, h' j =
            ∑ i, E₀ i * gam κ (velIn κ V (w i)) - ∑ i, h i) ↔
          ∑ i, h i * w i = ∑ j, h' j * w' j)) ∧
        (∑ i, h i * w i = ∑ j, h' j * w' j →
          ∑ i, E₀ i * gam κ (velIn κ V (w i)) = ∑ j, E₀' j * gam κ (velIn κ V (w' j)) ∧
          ∑ i, χ * (E₀ i * gam κ (velIn κ V (w i))) * velIn κ V (w i) =
            ∑ j, χ * (E₀' j * gam κ (velIn κ V (w' j))) * velIn κ V (w' j))) ∧
    -- (c) and the variable, with no A3-M: in every real inner-product space of velocities
    (∀ (w : ι → E) (w' : ι' → E) (E₀ : ι → ℝ) (E₀' : ι' → ℝ),
      (∀ i, κ * ‖w i‖ ^ 2 < 1) → (∀ j, κ * ‖w' j‖ ^ 2 < 1) →
      (∀ i, h i = E₀ i * gam κ ‖w i‖) → (∀ j, h' j = E₀' j * gam κ ‖w' j‖) →
      (∀ V : E, κ * ‖V‖ ^ 2 < 1 →
          (∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i =
              (gam κ ‖V‖ - 1) * ∑ i, h i - gam κ ‖V‖ * (κ * inner ℝ V (∑ i, h i • w i))) ∧
          (∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ - ∑ j, h' j =
              (gam κ ‖V‖ - 1) * ∑ j, h' j - gam κ ‖V‖ * (κ * inner ℝ V (∑ j, h' j • w' j))) ∧
          (∑ i, h i • w i = 0 →
            ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i =
                (∑ i, h i) * (Real.exp (Real.log (gam κ ‖V‖)) - 1) ∧
              (0 < ∑ i, h i → V ≠ 0 →
                0 < ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i))) ∧
        ((∀ V : E, κ * ‖V‖ ^ 2 < 1 →
            ∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ - ∑ j, h' j =
              ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ - ∑ i, h i) ↔
          ∑ i, h i • w i = ∑ j, h' j • w' j) ∧
        (∑ i, h i • w i = ∑ j, h' j • w' j → ∀ V : E, κ * ‖V‖ ^ 2 < 1 →
          ∑ i, E₀ i * gam κ ‖boostVel κ V (w i)‖ = ∑ j, E₀' j * gam κ ‖boostVel κ V (w' j)‖ ∧
          ∑ i, (χ * (E₀ i * gam κ ‖boostVel κ V (w i)‖)) • boostVel κ V (w i) =
            ∑ j, (χ * (E₀' j * gam κ ‖boostVel κ V (w' j)‖)) • boostVel κ V (w' j))) := by
  refine ⟨fun w w' E₀ E₀' hw hw' hfix hfix' V hV => ?_,
    fun w w' E₀ E₀' hw hw' hfix hfix' => ⟨fun V hV => ?_, ?_, fun hPv V hV => ?_⟩⟩
  · obtain ⟨b1, b2, b3, b4⟩ :=
      energies_and_variable_line κ χ hκ hχ h h' hE w w' hw hw' E₀ E₀' hfix hfix' V hV
    exact ⟨b1, b2, b3, fun hV0 => energies_alike_iff_balance_line κ hκ h h' hE w w' hw hw' E₀ E₀'
      hfix hfix' V hV hV0, fun hPb => (b4 hPb).2⟩
  · obtain ⟨b1, b2, b3, -⟩ :=
      energies_and_variable_every_direction κ χ hκ hχ h h' hE w w' hw hw' E₀ E₀' hfix hfix' V hV
    exact ⟨b1, b2, b3⟩
  · exact energies_alike_iff_balance_every_direction κ hκ h h' hE w w' hw hw' E₀ E₀' hfix hfix'
  · exact ((energies_and_variable_every_direction κ χ hκ hχ h h' hE w w' hw hw' E₀ E₀' hfix hfix'
      V hV).2.2.2 hPv).2

/-! ## 3. The axioms of every theorem -/

#print axioms cycles_close_iff_ratio_const
#print axioms cycle_return_sign
#print axioms cycle_legs_along_path
#print axioms constant_runs_a_machine_that_creates_energy
#print axioms compose_denom_pos
#print axioms velIn_split
#print axioms velIn_zero
#print axioms one_lt_gam
#print axioms energies_line
#print axioms sum_regroup_by_velocity
#print axioms agree_iff_every_test
#print axioms defect_line
#print axioms numPoly_eval
#print axioms numPoly_eval_good
#print axioms numPoly_eval_pole
#print axioms numPoly_zero
#print axioms numPoly_natDegree
#print axioms not_poles_infinite
#print axioms numPoly_balances
#print axioms numPoly_degree_three
#print axioms line_kept_iff_and_speeds
#print axioms boost_denom_pos
#print axioms gamma_facts
#print axioms boostNum_norm
#print axioms boostVel_gam
#print axioms boostVel_zero
#print axioms boostVel_along
#print axioms sum_boostNum
#print axioms defect_every_direction
#print axioms variable_every_direction
#print axioms energies_every_direction
#print axioms component_defect
#print axioms component_in_range
#print axioms agree_map
#print axioms exists_not_orthogonal
#print axioms exists_separating
#print axioms fixed_number_balance_kept_iff_nothing_exchanged
#print axioms cycle_sign_every
#print axioms light_cycles_suffice
#print axioms energies_and_variable_line
#print axioms energies_and_variable_every_direction
#print axioms energies_alike_iff_balance_line
#print axioms small_factor
#print axioms energies_alike_iff_balance_every_direction
#print axioms ce_l3_without_A3M

end Proofs.General.CircumstancesCounterexamples
