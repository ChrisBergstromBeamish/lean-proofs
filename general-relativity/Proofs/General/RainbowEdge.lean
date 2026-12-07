import Mathlib

/-!
# General/RainbowEdge: the own surface of every observer an outgoing quantum is with, along its path

Module `Proofs.General.RainbowEdge` (Document 11, `gr-doc11-beyond`). Imports Mathlib only.

Certified module: no `sorry`, no `admit`, no axiom declaration, no `native_decide`. Its last section prints the axioms of every theorem. No existing file of the root is changed: this file is new (LEAN-WRITER-5G, 6 December 2026, stage 1 of the proof batch, the author's go, msg_1464).

Rule 8 (DERIVE-RAINBOW-EDGE, its physics item 8; Document 10, E1, the merge; IMPORT, comparison side, never a premise here): one causal boundary for every observer, made by laying one observer's number, A's, over every place. These theorems give each observer its own surface, a threshold on its own clock rate (T), nested (N) and strictly growing (S) as the clock rate falls; two own surfaces are one set exactly when the clock rates agree or neither has a place (K3), and A's own surface lies strictly inside the own surface of every observer at a place where `f < 1`, the two with no place in common (A). Every sentence read "with his premise" rests on L11 (Document 6's reading, HINT), which no statement here uses. The burden is on the premise; agreement with general relativity is never a result.

Placed with their proofs, word for word, from
`<scratch root>\fix_rainbow_edge\RainbowEdge.lean` (DERIVE-RAINBOW-EDGE after
FIX-DERIVE-RAINBOW-EDGE), with the definitions `lengthOf` and `ratioA` and Steps 1 to 6:
* **`own_surface_along_quantum_path`** (register row R184, card RE-1, with conjunct (E) in K1's form);
* **`own_surfaces_same_iff`** (R187, the check's K3) and **`inside_sets_same_iff`** (R166, the check's K4);
* the members of the class (the `example`s at the end; not load bearing).
Not placed: K2 and K2′ (`never_on_iff_strictly_inside`, `never_on_ne_strictly_inside_without_continuity`;
no row of this part).

`lengthOf` is kept as a copy here: the root's `Proofs.General.CausalBoundary.lengthOf` is written on a
`Setting` (`2 * S.G * m / S.c ^ 2`), and the frozen statement is written on the reals `G`, `C`
(FROZEN.json row R184, `definitions`). No body, centre, number of bodies, shape, chosen clock, power or
region is named. There is no difference between inside and outside L.
-/

open Filter Topology Set

namespace Proofs.General.RainbowEdge

/-- `lengthOf G C m = 2·G·m/C²`, restated from `Proofs.General.CausalBoundary.lengthOf`
(gemini `Proofs/General/CausalBoundary.lean`, line 138: `2 * S.G * m / S.c ^ 2`), with the
setting's `S.G` and `S.c` written as the reals `G` and `C`. DEFINITION. -/
noncomputable def lengthOf (G C m : ℝ) : ℝ := 2 * G * m / C ^ 2

/-- A's ratio at a place: `Q = 2·G·𝓜_in/(C²·R)`, the length of the amount inside the surface of
equal clock rate through the place, in A's units, over that surface's area radius `R`. A name for a
formula (DEFINITION); no law enters it. -/
noncomputable def ratioA (G C Min R : ℝ) : ℝ := 2 * G * Min / (C ^ 2 * R)

/-- **Step 1. Each observer's own surface is a threshold on its own clock rate.**

For every `G > 0`, `C > 0`, every observer clock rate `φ > 0` in A's units (on a platform at `x`,
`φ = f(T, x)`; in any motion below C relative to the platform there, `φ = f(T, x)/γ`:
`moving_observer_reads`, gemini `Proofs/General/Motion.lean`), every amount `Min` inside a surface
of equal clock rate (any real number, in A's units) and every area radius `R > 0` of it, with
`m = Min/φ` the amount that observer reads inside (A3.2, A3.3: DEFINITION):
the surface is on or inside the observer's own surface exactly when `φ ≤ Q`; on it exactly when
`φ = Q`; strictly inside exactly when `φ < Q`.

It is conjunct (iii) of `own_length_surface_of_every_observer` with the place's clock rate cancelled
(G2: given by substitution; restated here as a step). For an observer in motion at a place other than
its own, the area radius taken with no factor is P12 (UNTRACED), as Document 10, 3.1 (iv) says. -/
theorem own_surface_threshold (G C φ Min R : ℝ) (hG : 0 < G) (hC : 0 < C) (hφ : 0 < φ)
    (hR : 0 < R) :
    (R ≤ lengthOf G C (Min / φ) ↔ φ ≤ ratioA G C Min R) ∧
      (R = lengthOf G C (Min / φ) ↔ φ = ratioA G C Min R) ∧
      (R < lengthOf G C (Min / φ) ↔ φ < ratioA G C Min R) := by
  have hC2 : 0 < C ^ 2 := by positivity
  have key : lengthOf G C (Min / φ) = ratioA G C Min R * R / φ := by
    unfold lengthOf ratioA
    field_simp
  rw [key]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hφ]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      nlinarith
    · intro h
      nlinarith
  · rw [eq_div_iff hφ.ne']
    constructor
    · intro h
      have h' : R * φ = R * ratioA G C Min R := by rw [h]; ring
      exact mul_left_cancel₀ hR.ne' h'
    · intro h
      rw [h]
      ring
  · rw [lt_div_iff₀ hφ]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      nlinarith
    · intro h
      nlinarith

/-- **Step 2. How the own surface changes with the observer.** For every two observers with clock
rates `φ, φ' > 0` in A's units:

* (a) the observer of the lower clock rate holds on or inside its own surface every surface the
  other holds (conjunct (v) of `own_length_surface_of_every_observer`, restated): when the clock rate
  of the observer the quantum is with falls, the set inside its own surface can only grow;
* (b) the two conditions agree for every amount and every area radius exactly when `φ = φ'`;
* (c) if `φ' < φ`, then for every positive amount there is a surface inside the second observer's
  own surface and outside the first's: the set grows strictly;
* (d) for an amount that is not zero, a surface on both own surfaces needs `φ = φ'` (conjunct (iv)
  of `own_length_surface_of_every_observer`, restated);
* (e) with `φ = f/γ`, `φ' = f'/γ'` (`moving_observer_reads`; `γ = 1` on a platform) and `W` the
  integral of f · dr between the two places divided by `C²`, so that `f' = f·exp W`
  (`clock_eq_exp_neg_fdr_integral_path`, `length_between_observers`): `φ' = φ·exp I` with
  `I = W − ln(γ'/γ)`, the integral of f · dr between the two observers with the work that changes
  their motion included (`fixed_amount_conserved_iff_fdr_zero`); so the own surface is the same
  exactly when `I = 0`, grows exactly when `I < 0` and shrinks exactly when `I > 0`. -/
theorem own_surface_change (G C : ℝ) (hG : 0 < G) (hC : 0 < C) :
    (∀ φ φ' Min R : ℝ, 0 < φ' → φ' ≤ φ → 0 < R →
      R ≤ lengthOf G C (Min / φ) → R ≤ lengthOf G C (Min / φ')) ∧
    (∀ φ φ' : ℝ, 0 < φ → 0 < φ' →
      ((∀ Min R : ℝ, 0 < R → (R ≤ lengthOf G C (Min / φ) ↔ R ≤ lengthOf G C (Min / φ'))) ↔
        φ = φ')) ∧
    (∀ φ φ' Min : ℝ, 0 < φ' → φ' < φ → 0 < Min →
      ∃ R : ℝ, 0 < R ∧ R ≤ lengthOf G C (Min / φ') ∧ ¬ R ≤ lengthOf G C (Min / φ)) ∧
    (∀ φ φ' Min R : ℝ, 0 < φ → 0 < φ' → 0 < R →
      R = lengthOf G C (Min / φ) → R = lengthOf G C (Min / φ') → φ = φ') ∧
    (∀ f f' γ γ' W : ℝ, 0 < f → 0 < γ → 0 < γ' → f' = f * Real.exp W →
      f' / γ' = f / γ * Real.exp (W - Real.log (γ' / γ)) ∧
      (f' / γ' = f / γ ↔ W - Real.log (γ' / γ) = 0) ∧
      (f' / γ' < f / γ ↔ W - Real.log (γ' / γ) < 0) ∧
      (f / γ < f' / γ' ↔ 0 < W - Real.log (γ' / γ))) := by
  have hC2 : 0 < C ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a)
    intro φ φ' Min R hφ' hle hR h
    have hφ : 0 < φ := lt_of_lt_of_le hφ' hle
    rw [(own_surface_threshold G C φ Min R hG hC hφ hR).1] at h
    rw [(own_surface_threshold G C φ' Min R hG hC hφ' hR).1]
    linarith
  · -- (b)
    intro φ φ' hφ hφ'
    constructor
    · intro h
      -- the amount whose ratio, at the radius one, is φ; then the one whose ratio is φ'
      have hQ : ∀ ψ : ℝ, ratioA G C (C ^ 2 * ψ / (2 * G)) 1 = ψ := by
        intro ψ
        unfold ratioA
        field_simp
      have h1 := (h (C ^ 2 * φ / (2 * G)) 1 one_pos)
      have h2 := (h (C ^ 2 * φ' / (2 * G)) 1 one_pos)
      rw [(own_surface_threshold G C φ _ 1 hG hC hφ one_pos).1,
        (own_surface_threshold G C φ' _ 1 hG hC hφ' one_pos).1, hQ] at h1 h2
      have a1 : φ' ≤ φ := h1.1 le_rfl
      have a2 : φ ≤ φ' := h2.2 le_rfl
      linarith
    · intro h Min R _
      rw [h]
  · -- (c)
    intro φ φ' Min hφ' hlt hM
    have hφ : 0 < φ := lt_trans hφ' hlt
    refine ⟨lengthOf G C (Min / φ'), ?_, le_rfl, ?_⟩
    · unfold lengthOf
      positivity
    · have hRp : 0 < lengthOf G C (Min / φ') := by
        unfold lengthOf
        positivity
      rw [(own_surface_threshold G C φ Min _ hG hC hφ hRp).1]
      have hQ : ratioA G C Min (lengthOf G C (Min / φ')) = φ' := by
        unfold ratioA lengthOf
        field_simp
      rw [hQ]
      linarith
  · -- (d)
    intro φ φ' Min R hφ hφ' hR h1 h2
    have e1 := (own_surface_threshold G C φ Min R hG hC hφ hR).2.1.1 h1
    have e2 := (own_surface_threshold G C φ' Min R hG hC hφ' hR).2.1.1 h2
    rw [e1, e2]
  · -- (e)
    intro f f' γ γ' W hf hγ hγ' hW
    have hexp : f' / γ' = f / γ * Real.exp (W - Real.log (γ' / γ)) := by
      rw [Real.exp_sub, Real.exp_log (div_pos hγ' hγ), hW]
      field_simp
    have hφ : 0 < f / γ := div_pos hf hγ
    refine ⟨hexp, ?_, ?_, ?_⟩
    · rw [hexp]
      constructor
      · intro h
        have h1 : Real.exp (W - Real.log (γ' / γ)) = 1 := by
          have := mul_left_cancel₀ hφ.ne' (h.trans (mul_one (f / γ)).symm)
          exact this
        exact Real.exp_eq_one_iff _ |>.mp h1
      · intro h
        rw [h, Real.exp_zero, mul_one]
    · rw [hexp]
      constructor
      · intro h
        have h1 : Real.exp (W - Real.log (γ' / γ)) < 1 := by
          by_contra hc
          push Not at hc
          nlinarith
        exact Real.exp_lt_one_iff.mp h1
      · intro h
        have h1 := Real.exp_lt_one_iff.mpr h
        nlinarith
    · rw [hexp]
      constructor
      · intro h
        have h1 : 1 < Real.exp (W - Real.log (γ' / γ)) := by
          by_contra hc
          push Not at hc
          nlinarith
        exact Real.one_lt_exp_iff.mp h1
      · intro h
        have h1 := Real.one_lt_exp_iff.mpr h
        nlinarith

/-- **Step 3. The passage.** Along every path of the quantum, labelled by `s` in `[a, b]`,
with `Qx s` A's ratio at the quantum's place and `φ s` the clock rate of the observer it is with
there (any chain; a constant `φ` is one observer held fixed), both continuous: if the quantum is on
or inside that observer's own surface at `a` and outside it at `b`, there is a moment at which it is
on the own surface of the observer it is with. (`intermediate_value_Icc'`; the same step as
conjunct (X) of `registration_edge_of_every_observer`, for this function.) -/
theorem passage_on_path (Qx φ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hQ : ContinuousOn Qx (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (ha : φ a ≤ Qx a) (hb : Qx b < φ b) : ∃ s ∈ Icc a b, Qx s = φ s := by
  have hg : ContinuousOn (fun s => Qx s - φ s) (Icc a b) := hQ.sub hφ
  have hmem : (0 : ℝ) ∈ Icc ((fun s => Qx s - φ s) b) ((fun s => Qx s - φ s) a) := by
    simp only [mem_Icc]
    constructor <;> linarith
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' hab hg hmem
  exact ⟨s, hs, by simp only at hsv; linarith⟩

/-- **Step 4. Never reaching it, toward infinite distance.** For every filter `l` along the path
(the approach to infinite distance is one), with A's ratio at the quantum's place tending to zero
(a HYPOTHESIS of the path: the area radius without bound along it, the amount inside bounded):

* (a) if the quantum stays strictly inside the own surface of the observer it is with, the clock
  rate of that observer tends to zero;
* (b) with that clock rate `φ = f/γ` (`moving_observer_reads`) and the clock rate of the platform at
  the quantum's place tending to 1 (A's units at infinite distance: DEFINITION), the energy factor
  `γ` of the observer it is with, relative to the platform at its place, tends to infinity
  (`Tendsto γ l atTop`; FIX-DERIVE-RAINBOW-EDGE, corrections C10 to C13: this was "has no bound");
* (c) for every chain whose clock rate stays above a positive number (in particular every chain
  whose energy factor relative to the platforms stays below a bound, with `f → 1`), the quantum
  ends outside the own surface of the observer it is with. -/
theorem never_reached_limit {ι : Type*} (l : Filter ι) (Qx φ fx γ : ι → ℝ)
    (hQ : Tendsto Qx l (𝓝 0)) :
    ((∀ᶠ s in l, 0 < φ s ∧ φ s < Qx s) → Tendsto φ l (𝓝 0)) ∧
    ((∀ᶠ s in l, 0 < φ s ∧ φ s < Qx s) → Tendsto fx l (𝓝 1) →
      (∀ᶠ s in l, 0 < γ s ∧ φ s = fx s / γ s) → Tendsto γ l atTop) ∧
    (∀ c : ℝ, 0 < c → (∀ᶠ s in l, c ≤ φ s) → ∀ᶠ s in l, Qx s < φ s) ∧
    (∀ Γ : ℝ, 0 < Γ → Tendsto fx l (𝓝 1) →
      (∀ᶠ s in l, 0 < γ s ∧ γ s ≤ Γ ∧ φ s = fx s / γ s) → ∀ᶠ s in l, Qx s < φ s) := by
  have hA : (∀ᶠ s in l, 0 < φ s ∧ φ s < Qx s) → Tendsto φ l (𝓝 0) := by
    intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ
      (h.mono fun s hs => hs.1.le) (h.mono fun s hs => hs.2.le)
  have hC : ∀ c : ℝ, 0 < c → (∀ᶠ s in l, c ≤ φ s) → ∀ᶠ s in l, Qx s < φ s := by
    intro c hc hφc
    have h1 : ∀ᶠ s in l, Qx s < c := hQ.eventually (gt_mem_nhds hc)
    filter_upwards [h1, hφc] with s hs1 hs2
    linarith
  refine ⟨hA, ?_, hC, ?_⟩
  · intro h hf hγ
    have hφ0 : Tendsto φ l (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hA h, h.mono fun s hs => hs.1⟩
    have hinv : Tendsto (fun s => (φ s)⁻¹) l atTop := tendsto_inv_nhdsGT_zero.comp hφ0
    have hprod : Tendsto (fun s => fx s * (φ s)⁻¹) l atTop :=
      Tendsto.pos_mul_atTop one_pos hf hinv
    refine hprod.congr' ?_
    filter_upwards [h, hγ] with s hs1 hs2
    obtain ⟨hφpos, -⟩ := hs1
    obtain ⟨hγpos, hφeq⟩ := hs2
    rw [hφeq] at hφpos ⊢
    have hfpos : 0 < fx s := by
      by_contra hc
      push Not at hc
      have : fx s / γ s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hγpos.le
      linarith
    field_simp
  · intro Γ hΓ hf hγ
    have hhalf : ∀ᶠ s in l, (1 : ℝ) / 2 < fx s := hf.eventually (lt_mem_nhds (by norm_num))
    apply hC (1 / 2 / Γ) (by positivity)
    filter_upwards [hhalf, hγ] with s hs1 hs2
    obtain ⟨hγpos, hγle, hφeq⟩ := hs2
    rw [hφeq]
    have hfpos : 0 < fx s := by linarith
    rw [div_le_div_iff₀ hΓ hγpos]
    nlinarith

/-- **Step 5. The receding chain, on every path along which `fx` and `Qx` are continuous and
positive** (an instance of Step 5′ below, which needs no continuity; kept so that the derivation's
citations of Step 5 stay valid; FIX-DERIVE-RAINBOW-EDGE: this heading said "on every path with an
amount inside", which Step 5′ shows is wider than the exact class). For every path `[a, b]` along
which the clock rate `fx` of the platform at the quantum's place and A's ratio `Qx` there are
continuous and positive, there is a chain of observers at the quantum's places, each in motion below
C relative to the platform there (`γ = fx/φ ≥ 1`), whose clock rate `φ` never rises (so the own
surface of the observer the quantum is with only grows: Step 2 (a)) and stays below `Qx` (so the
quantum is strictly inside it at every moment: Step 1). The construction:
`φ(s) = inf over t in [a, s] of min(fx t, Qx t / 2)`. -/
theorem receding_chain_exists (fx Qx : ℝ → ℝ) (a b : ℝ)
    (hf : ContinuousOn fx (Icc a b)) (hQ : ContinuousOn Qx (Icc a b))
    (hfpos : ∀ s ∈ Icc a b, 0 < fx s) (hQpos : ∀ s ∈ Icc a b, 0 < Qx s) :
    ∃ φ : ℝ → ℝ, AntitoneOn φ (Icc a b) ∧
      ∀ s ∈ Icc a b, 0 < φ s ∧ φ s ≤ fx s ∧ φ s < Qx s := by
  set h : ℝ → ℝ := fun t => min (fx t) (Qx t / 2) with hdef
  have hcont : ContinuousOn h (Icc a b) := hf.inf (hQ.div_const 2)
  have hpos : ∀ t ∈ Icc a b, 0 < h t := by
    intro t ht
    have h1 := hfpos t ht
    have h2 := hQpos t ht
    simp only [hdef]
    exact lt_min h1 (by linarith)
  set φ : ℝ → ℝ := fun s => sInf (h '' Icc a s) with hφdef
  have hsub : ∀ s ∈ Icc a b, Icc a s ⊆ Icc a b := by
    intro s hs t ht
    exact ⟨ht.1, le_trans ht.2 hs.2⟩
  have hbdd : ∀ s ∈ Icc a b, BddBelow (h '' Icc a s) := by
    intro s hs
    exact (isCompact_Icc.image_of_continuousOn (hcont.mono (hsub s hs))).bddBelow
  have hne : ∀ s ∈ Icc a b, (h '' Icc a s).Nonempty := by
    intro s hs
    exact ⟨h a, mem_image_of_mem h ⟨le_rfl, hs.1⟩⟩
  have hle : ∀ s ∈ Icc a b, φ s ≤ h s := by
    intro s hs
    exact csInf_le (hbdd s hs) (mem_image_of_mem h ⟨hs.1, le_rfl⟩)
  have hφpos : ∀ s ∈ Icc a b, 0 < φ s := by
    intro s hs
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hs.1)
      (hcont.mono (hsub s hs))
    have hleast : IsLeast (h '' Icc a s) (h t) := by
      refine ⟨mem_image_of_mem h ht, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      exact hmin hu
    have heq : φ s = h t := hleast.csInf_eq
    rw [heq]
    exact hpos t (hsub s hs ht)
  refine ⟨φ, fun s hs s' hs' hss' => ?_, ?_⟩
  · have hsubset : h '' Icc a s ⊆ h '' Icc a s' :=
      image_mono (Icc_subset_Icc le_rfl hss')
    exact csInf_le_csInf (hbdd s' hs') (hne s hs) hsubset
  · intro s hs
    refine ⟨hφpos s hs, ?_, ?_⟩
    · exact le_trans (hle s hs) (min_le_left _ _)
    · have h1 : h s ≤ Qx s / 2 := min_le_right _ _
      have h2 := hQpos s hs
      linarith [hle s hs]

/-- **Step 5′ (K1 of the check). The receding chain exists exactly when `min(f, Q)` has a positive
lower bound on the stretch; and then a strictly falling chain exists.** No continuity is needed.

Carried in by FIX-DERIVE-RAINBOW-EDGE, statement and proof word for word, from
`RainbowEdgeCheck.receding_chain_iff_lower_bound` (CHECK-DERIVE-RAINBOW-EDGE,
`<scratch root>\check_rainbow_edge\RainbowEdgeCheck.lean`, its (K1)). It is
conjunct (E) of the headline (the check's correction C20). Over every real function and every
stretch `[a, b]`: GENERAL. -/
theorem receding_chain_iff_lower_bound (fx Qx : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ((∃ φ : ℝ → ℝ, AntitoneOn φ (Icc a b) ∧
        ∀ s ∈ Icc a b, 0 < φ s ∧ φ s ≤ fx s ∧ φ s < Qx s) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, c ≤ fx s ∧ c ≤ Qx s) ∧
    ((∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, c ≤ fx s ∧ c ≤ Qx s) →
      ∃ φ : ℝ → ℝ, StrictAntiOn φ (Icc a b) ∧
        ∀ s ∈ Icc a b, 0 < φ s ∧ φ s ≤ fx s ∧ φ s < Qx s) := by
  have hstrict : (∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, c ≤ fx s ∧ c ≤ Qx s) →
      ∃ φ : ℝ → ℝ, StrictAntiOn φ (Icc a b) ∧
        ∀ s ∈ Icc a b, 0 < φ s ∧ φ s ≤ fx s ∧ φ s < Qx s := by
    rintro ⟨c, hc, hb⟩
    refine ⟨fun s => c / 2 * Real.exp (a - s), ?_, ?_⟩
    · intro s _ t _ hst
      have h1 : Real.exp (a - t) < Real.exp (a - s) := Real.exp_lt_exp.2 (by linarith)
      have hc2 : 0 < c / 2 := by positivity
      exact mul_lt_mul_of_pos_left h1 hc2
    · intro s hs
      have he : Real.exp (a - s) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith [hs.1]
      have hep : 0 < Real.exp (a - s) := Real.exp_pos _
      have hle : c / 2 * Real.exp (a - s) ≤ c / 2 := by
        have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ c / 2)
        simpa using this
      obtain ⟨h1, h2⟩ := hb s hs
      refine ⟨by positivity, by linarith, by linarith⟩
  refine ⟨⟨?_, fun h => ?_⟩, hstrict⟩
  · rintro ⟨φ, hanti, hφ⟩
    have hbmem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    refine ⟨φ b, (hφ b hbmem).1, fun s hs => ?_⟩
    have hle : φ b ≤ φ s := hanti hs hbmem hs.2
    obtain ⟨-, h2, h3⟩ := hφ s hs
    exact ⟨le_trans hle h2, le_of_lt (lt_of_le_of_lt hle h3)⟩
  · obtain ⟨φ, hφ, hprop⟩ := hstrict h
    exact ⟨φ, hφ.antitoneOn, hprop⟩

/-- **Step 6. The place of A's own surface, and the observers there.** For every place whose
platform clock rate `f` satisfies `0 < f < 1` and every observer there, on its platform or in any
motion below C (`γ ≥ 1`, `φ = f/γ`, `moving_observer_reads`: `f/γ ≤ f`), and every positive amount
inside and area radius `R`: `φ < 1`; if the surface is A's own surface (`R = lengthOf (Min/1)`, the
observer at infinite distance), it lies strictly inside that observer's own surface, and the two own
surfaces have no place in common. -/
theorem A_surface_inside_frames (G C f γ Min R : ℝ) (hG : 0 < G) (hC : 0 < C) (hf : 0 < f)
    (hf1 : f < 1) (hγ : 1 ≤ γ) (hR : 0 < R) (hA : R = lengthOf G C (Min / 1)) :
    f / γ < 1 ∧ R < lengthOf G C (Min / (f / γ)) ∧ R ≠ lengthOf G C (Min / (f / γ)) := by
  have hγpos : 0 < γ := lt_of_lt_of_le one_pos hγ
  have hφ : 0 < f / γ := div_pos hf hγpos
  have hφ1 : f / γ < 1 := by
    rw [div_lt_one hγpos]
    linarith
  have hQ1 : (1 : ℝ) = ratioA G C Min R :=
    (own_surface_threshold G C 1 Min R hG hC one_pos hR).2.1.1 hA
  have hin : R < lengthOf G C (Min / (f / γ)) := by
    rw [(own_surface_threshold G C (f / γ) Min R hG hC hφ hR).2.2]
    rw [← hQ1]
    exact hφ1
  exact ⟨hφ1, hin, ne_of_lt hin⟩

/-- **DERIVE-RAINBOW-EDGE, the one general statement** (card RE-1, frozen as
`own_surface_along_quantum_path`, register row R184). Steps 1 to 6, together, for every `G > 0` and `C > 0`:
(T) the threshold; (N) the nesting; (I) the change exactly with `I = W − ln(γ'/γ)`; (S) the strict
growth; (P) the passage on a path; (L) never reaching it toward infinite distance, and the chains
that end outside; (E) the receding chain exactly on the stretches along which `min(f, Q)` has a
positive lower bound, and then a strictly falling one (Step 5′, K1 of the check; correction C20; no
continuity); (A) the place of A's own surface and the observers there.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R184, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 24 (PLACE); placed from `patterns_codex2\fix_rainbow_edge\RainbowEdge.lean` line 422; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 070a2dd36953244b...). Class: GENERAL (every real value, every filter, every function). -/
theorem own_surface_along_quantum_path (G C : ℝ) (hG : 0 < G) (hC : 0 < C) :
    -- (T)
    (∀ φ Min R : ℝ, 0 < φ → 0 < R →
      (R ≤ lengthOf G C (Min / φ) ↔ φ ≤ ratioA G C Min R) ∧
      (R = lengthOf G C (Min / φ) ↔ φ = ratioA G C Min R) ∧
      (R < lengthOf G C (Min / φ) ↔ φ < ratioA G C Min R)) ∧
    -- (N)
    (∀ φ φ' Min R : ℝ, 0 < φ' → φ' ≤ φ → 0 < R →
      R ≤ lengthOf G C (Min / φ) → R ≤ lengthOf G C (Min / φ')) ∧
    -- (I)
    (∀ f f' γ γ' W : ℝ, 0 < f → 0 < γ → 0 < γ' → f' = f * Real.exp W →
      (f' / γ' = f / γ ↔ W - Real.log (γ' / γ) = 0) ∧
      (f' / γ' < f / γ ↔ W - Real.log (γ' / γ) < 0) ∧
      (f / γ < f' / γ' ↔ 0 < W - Real.log (γ' / γ))) ∧
    -- (S)
    (∀ φ φ' Min : ℝ, 0 < φ' → φ' < φ → 0 < Min →
      ∃ R : ℝ, 0 < R ∧ R ≤ lengthOf G C (Min / φ') ∧ ¬ R ≤ lengthOf G C (Min / φ)) ∧
    -- (P)
    (∀ (Qx φ : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn Qx (Icc a b) →
      ContinuousOn φ (Icc a b) → φ a ≤ Qx a → Qx b < φ b → ∃ s ∈ Icc a b, Qx s = φ s) ∧
    -- (L)
    (∀ (ι : Type) (l : Filter ι) (Qx φ fx γ : ι → ℝ), Tendsto Qx l (𝓝 0) →
      ((∀ᶠ s in l, 0 < φ s ∧ φ s < Qx s) → Tendsto φ l (𝓝 0)) ∧
      ((∀ᶠ s in l, 0 < φ s ∧ φ s < Qx s) → Tendsto fx l (𝓝 1) →
        (∀ᶠ s in l, 0 < γ s ∧ φ s = fx s / γ s) → Tendsto γ l atTop) ∧
      (∀ c : ℝ, 0 < c → (∀ᶠ s in l, c ≤ φ s) → ∀ᶠ s in l, Qx s < φ s) ∧
      (∀ Γ : ℝ, 0 < Γ → Tendsto fx l (𝓝 1) →
        (∀ᶠ s in l, 0 < γ s ∧ γ s ≤ Γ ∧ φ s = fx s / γ s) → ∀ᶠ s in l, Qx s < φ s)) ∧
    -- (E), in K1's exact form (correction C20)
    (∀ (fx Qx : ℝ → ℝ) (a b : ℝ), a ≤ b →
      ((∃ φ : ℝ → ℝ, AntitoneOn φ (Icc a b) ∧
          ∀ s ∈ Icc a b, 0 < φ s ∧ φ s ≤ fx s ∧ φ s < Qx s) ↔
        ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, c ≤ fx s ∧ c ≤ Qx s) ∧
      ((∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, c ≤ fx s ∧ c ≤ Qx s) →
        ∃ φ : ℝ → ℝ, StrictAntiOn φ (Icc a b) ∧
          ∀ s ∈ Icc a b, 0 < φ s ∧ φ s ≤ fx s ∧ φ s < Qx s)) ∧
    -- (A)
    (∀ f γ Min R : ℝ, 0 < f → f < 1 → 1 ≤ γ → 0 < R → R = lengthOf G C (Min / 1) →
      f / γ < 1 ∧ R < lengthOf G C (Min / (f / γ)) ∧ R ≠ lengthOf G C (Min / (f / γ))) := by
  have hch := own_surface_change G C hG hC
  refine ⟨fun φ Min R hφ hR => own_surface_threshold G C φ Min R hG hC hφ hR, hch.1, ?_,
    hch.2.2.1,
    fun Qx φ a b hab hQ hφ ha hb => passage_on_path Qx φ a b hab hQ hφ ha hb,
    fun ι l Qx φ fx γ hQ => never_reached_limit l Qx φ fx γ hQ,
    fun fx Qx a b hab => receding_chain_iff_lower_bound fx Qx a b hab,
    fun f γ Min R hf hf1 hγ hR hA => A_surface_inside_frames G C f γ Min R hG hC hf hf1 hγ hR hA⟩
  intro f f' γ γ' W hf hγ hγ' hW
  obtain ⟨-, h1, h2, h3⟩ := hch.2.2.2.2 f f' γ γ' W hf hγ hγ' hW
  exact ⟨h1, h2, h3⟩

/-! ## The check's statements K3 and K4 (CHECK-DERIVE-RAINBOW-EDGE), carried in word for word -/

/-- (K3) In one arrangement (every set `Y` of places, every function `Q` on it), two own surfaces
`{Q = φ}` and `{Q = φ'}` are the same set exactly when `φ = φ'` or neither has a place.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R187, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 25 (PLACE); placed from `patterns_codex2\fix_rainbow_edge\RainbowEdge.lean` line 512; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` e3f3073398de5550...). Class: GENERAL (every set of places, every Q, every two clock rates). -/
theorem own_surfaces_same_iff {Y : Type*} (Q : Y → ℝ) (φ φ' : ℝ) :
    {y | Q y = φ} = {y | Q y = φ'} ↔ (φ = φ' ∨ ∀ y, Q y ≠ φ ∧ Q y ≠ φ') := by
  constructor
  · intro h
    by_cases hex : ∃ y, Q y = φ ∨ Q y = φ'
    · left
      obtain ⟨y, hy⟩ := hex
      rcases hy with hy | hy
      · have : y ∈ {y | Q y = φ'} := h ▸ (show y ∈ {y | Q y = φ} from hy)
        simp only [mem_ofPred_eq] at this
        rw [← hy, this]
      · have : y ∈ {y | Q y = φ} := h.symm ▸ (show y ∈ {y | Q y = φ'} from hy)
        simp only [mem_ofPred_eq] at this
        rw [← this, hy]
    · right
      push Not at hex
      exact hex
  · rintro (h | h)
    · rw [h]
    · ext y
      simp only [mem_ofPred_eq]
      exact ⟨fun hy => absurd hy (h y).1, fun hy => absurd hy (h y).2⟩

/-- (K4) In one arrangement, for `φ' < φ`: the set inside the own surface of clock rate `φ'`
holds the other's, and the two are the same exactly when no place has `Q` in `[φ', φ)`.

Placement (LEAN-WRITER-5G, 6 December 2026): register row R166, `plan\STAGE1_WRITING_PLAN.md` ROOT-G part 1 # 26 (PLACE); placed from `patterns_codex2\fix_rainbow_edge\RainbowEdge.lean` line 537; the statement is the text frozen in `plan\FROZEN.json`, byte for byte (`tools\freeze_hash.py` `sha256_full` 40e120db887e837c...). Class: GENERAL (every set of places, every Q, every two clock rates phi' < phi). -/
theorem inside_sets_same_iff {Y : Type*} (Q : Y → ℝ) (φ φ' : ℝ) (hlt : φ' < φ) :
    {y | φ ≤ Q y} ⊆ {y | φ' ≤ Q y} ∧
      ({y | φ ≤ Q y} = {y | φ' ≤ Q y} ↔ ∀ y, ¬ (φ' ≤ Q y ∧ Q y < φ)) := by
  refine ⟨fun y hy => le_trans hlt.le hy, ?_⟩
  constructor
  · intro h y ⟨h1, h2⟩
    have : y ∈ {y | φ ≤ Q y} := h.symm ▸ (show y ∈ {y | φ' ≤ Q y} from h1)
    simp only [mem_ofPred_eq] at this
    linarith
  · intro h
    ext y
    simp only [mem_ofPred_eq]
    constructor
    · intro hy; linarith
    · intro hy
      by_contra hc
      push Not at hc
      exact h y ⟨hy, hc⟩

/-! ## Members of the class (non-vacuity of the hypotheses; not load bearing)

Each `example` exhibits functions meeting the hypotheses of a conjunct whose hypotheses are not
trivially met, so that no conjunct is empty. They carry no result and name no arrangement. -/

/-- (P) is not empty: a ratio that falls through a constant clock rate on `[0, 1]`. -/
example : ∃ (Qx φ : ℝ → ℝ) (a b : ℝ), a ≤ b ∧ ContinuousOn Qx (Icc a b) ∧
    ContinuousOn φ (Icc a b) ∧ φ a ≤ Qx a ∧ Qx b < φ b :=
  ⟨fun s => 1 - s, fun _ => 1 / 2, 0, 1, zero_le_one,
    (continuous_const.sub continuous_id).continuousOn, continuousOn_const,
    by norm_num, by norm_num⟩

/-- Step 5's hypotheses are not empty: constant positive functions on `[0, 1]`. ((E) in K1's form
is an equivalence, with no hypothesis to meet beyond `a ≤ b`.) -/
example : ∃ (fx Qx : ℝ → ℝ) (a b : ℝ), ContinuousOn fx (Icc a b) ∧ ContinuousOn Qx (Icc a b) ∧
    (∀ s ∈ Icc a b, 0 < fx s) ∧ (∀ s ∈ Icc a b, 0 < Qx s) :=
  ⟨fun _ => 1, fun _ => 1, 0, 1, continuousOn_const, continuousOn_const,
    fun _ _ => one_pos, fun _ _ => one_pos⟩

/-- (L) is not empty: along `atTop` on the reals, `Qx s = 1/s → 0`, `φ s = 1/(2 s²)` below it
(for `s > 1`), `fx = 1`, `γ s = 2 s²`. -/
example : ∃ (Qx φ fx γ : ℝ → ℝ), Tendsto Qx atTop (𝓝 0) ∧
    (∀ᶠ s in atTop, 0 < φ s ∧ φ s < Qx s) ∧ Tendsto fx atTop (𝓝 1) ∧
    (∀ᶠ s in atTop, 0 < γ s ∧ φ s = fx s / γ s) := by
  refine ⟨fun s => s⁻¹, fun s => (2 * s ^ 2)⁻¹, fun _ => 1, fun s => 2 * s ^ 2,
    tendsto_inv_atTop_zero, ?_, tendsto_const_nhds, ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    refine ⟨by positivity, ?_⟩
    rw [inv_lt_inv₀ (by positivity) hs0]
    nlinarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact ⟨by positivity, by simp⟩


end Proofs.General.RainbowEdge

/-! ## The axioms of every theorem of this module -/

#print axioms Proofs.General.RainbowEdge.own_surface_threshold
#print axioms Proofs.General.RainbowEdge.own_surface_change
#print axioms Proofs.General.RainbowEdge.passage_on_path
#print axioms Proofs.General.RainbowEdge.never_reached_limit
#print axioms Proofs.General.RainbowEdge.receding_chain_exists
#print axioms Proofs.General.RainbowEdge.receding_chain_iff_lower_bound
#print axioms Proofs.General.RainbowEdge.A_surface_inside_frames
#print axioms Proofs.General.RainbowEdge.own_surface_along_quantum_path
#print axioms Proofs.General.RainbowEdge.own_surfaces_same_iff
#print axioms Proofs.General.RainbowEdge.inside_sets_same_iff
