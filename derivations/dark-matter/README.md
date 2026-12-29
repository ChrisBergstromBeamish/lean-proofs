# A dark matter candidate

An isolated wave can belong to **A ∖ B**. The part where it changes with time, slopes across space or is away from zero must occupy positive physical weight in the chosen region. The same wave gives no direct record in the chosen catalogue.

## Two sets, four checks

A · **Everything that contributes to gravity.** The model counts this wave’s positive E/C² toward gravity. Read A₁ and A₂ in order.

B · **Everything that can be observed.** Here observation means a possible direct record with gravity held fixed. Read B₁ and B₂ in order.

```mermaid
flowchart TD
 Q["One isolated profile q"] --> A["A · Everything that contributes to gravity."]
 Q --> B["B · Everything that can be observed."]
 A --> L["A₁ · Positive local energy"]
 L -->|positive physical weight| R["A₂ · Positive E/C² in the region"]
 B --> S["B₁ · Necessary routes for a record"]
 S -->|neither route available| N["B₂ · No direct record"]
 R -->|in A| D["q ∈ A ∖ B"]
 N -->|outside B| D
```

## Premises and limits

Use one observer K, one time and a region inside the causal boundary. Each admissible state retains the twelve internal directions. The profile is uniform in charge, spin and color. It has no other component and no incident carrier.

The [free law and gravity premise](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/PREMISES.md#bare-wave-energy) give the interpretation of the calculation. The caller supplies the actual derivatives and joint physical measure. Lean accepts these data as inputs. It does not derive their physical accuracy, the completeness of the catalogue or the abundance of this candidate.

For rate u, three physical slopes s, value q and zero internal derivatives, e = (|u|²/f + f C² Σⱼ|sⱼ|² + f v²k₀²|q|²)/2, with the rest constant k₀² = 1/(4R_S²) + 1/R_C² and v the speed in the internal directions, equal to C in D1. Integrate e over the allowed states placing the tagged slot in R. At a zero crossing with no spatial slope and |u|²/f = 4 J/m³ across 2 m³, E = 4 J. The normalized internal integral contributes a factor of one in this example. A stationary uniform profile away from zero gives e = f v²k₀²|q|²/2.

## Checked declarations

The [Lean revision](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/DarkMatter.lean) (ebf4440905) fixes the types. Each entry pairs the declaration with the reasoning in [chain.json](chain.json). The two internal receiver route names in Lean both belong to the public B branch. “Uses” gives the direct project theorem calls.

<a id="darkmatter-candidate"></a>

### Conclusion · [DarkMatter.candidate](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/DarkMatter.lean#L52)

**Premise** · Use the same isolated profile q on both sides. Supply its rate and spatial derivatives, a positive clock, positive speeds and radii, a measurable window and an integrable free density.

**Inputs** · Catalogue, observer’s allowed states and measure, slot, C, v, R_S, R_C, f, derivative maps, region R and profile q.

**Pseudocode** · Use regionalAmount with the twelve internal derivatives and both auxiliary energy entries set to zero. Forward, keep membership in A and read off positive weight. Backward, combine positive weight with noObservation.

**Output** · q ∈ A ∖ B if and only if the part where its rate, a slope or its value is nonzero occupies positive physical weight inside R.

**Uses** · [RegionalWave.regionalAmount](#regionalwave-regionalamount), [DarkMatter.noObservation](#darkmatter-noobservation)

<details><summary>Lean type</summary>

```lean
theorem candidate {n : ℕ} {g : DM.Grid n} (cat : DM.Catalogue g)
    {ι : Type} {τ : ℝ} {D : Region} {S : Set (Joint ι τ D)}
    [MeasurableSpace (Allowed S)] (μ : Measure (Allowed S))
    (i : ι) (C v Rs Rc : ℝ) (f : Slice τ D → ℝ)
    (rate : Profile → Allowed S → ℂ) (space : Profile → Allowed S → Fin 3 → ℂ)
    (R : Set (Slice τ D)) (q : Profile)
    (hC : 0 < C) (hv : 0 < v) (hRs : 0 < Rs) (hRc : 0 < Rc)
    (hf : ∀ w : Allowed S, 0 < f (place i w))
    (hW : MeasurableSet {w : Allowed S | place i w ∈ R})
    (he : IntegrableOn (RegionalWave.density i C v Rs Rc f (value i q) (rate q) (space q)
        (fun _ _ => 0))
      {w : Allowed S | place i w ∈ R} μ) :
    q ∈ A μ i C v Rs Rc f rate space R \ B cat ↔
    0 < μ ({w | rate q w ≠ 0 ∨ (∃ j, space q w j ≠ 0) ∨ q (place i w).val ≠ 0} ∩
      {w | place i w ∈ R})
```

</details>

<a id="regionalwave-localenergy"></a>

### A₁ · [RegionalWave.localEnergy](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Helpers/Density.lean#L17)

**Premise** · Use the free static law D1/T03 with its rest constant at one allowed state, with C, v, R_S, R_C and f positive and all twelve internal derivatives zero.

**Inputs** · One tagged slot of the joint state, speeds, radii, clock, value, time rate and spatial and internal derivatives.

**Pseudocode** · Drop the internal zeros. The rest constant is positive. All three remaining terms are nonnegative squares with positive factors. A nonzero rate, any nonzero slope or a nonzero value makes one term positive.

**Output** · Density is nonnegative. It is positive exactly where the rate, at least one physical spatial slope or the value is nonzero.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
theorem localEnergy : delta% densityRequest

def densityRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    (i : ι) (C v Rs Rc : ℝ) (f : Slice τ D → ℝ) (value rate : Allowed S → ℂ)
    (space : Allowed S → Fin 3 → ℂ) (inner : Allowed S → Fin 12 → ℂ)
    (w : Allowed S),
    0 < C → 0 < v → 0 < Rs → 0 < Rc → 0 < f (place i w) → (∀ a, inner w a = 0) →
    let e := density i C v Rs Rc f value rate space inner w
    0 ≤ e ∧ (0 < e ↔ rate w ≠ 0 ∨ (∃ j, space w j ≠ 0) ∨ value w ≠ 0)
```

</details>

<a id="regionalwave-regionalamount"></a>

### A₂ · [RegionalWave.regionalAmount](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Regional.lean#L19)

**Premise** · Use the local hypotheses at every allowed state. The regional window W is measurable and the density is integrable on W.

**Inputs** · Joint physical measure μ, slot, C, v, R_S, R_C, f, value, derivatives, region R and signed energies B₀ and B₁ of the other entries.

**Pseudocode** · Use localEnergy to identify the support. Integrate on W, apply the positive integral criterion and divide by C². Cancel the same denominator in the total before and after.

**Output** · E/C² ≥ 0. It is positive exactly when the support in W has positive measure. Also (B₁ + E)/C² = B₀/C² exactly when B₁ − B₀ = −E. These energy labels are unrelated to set B.

**Uses** · [RegionalWave.localEnergy](#regionalwave-localenergy)

<details><summary>Lean type</summary>

```lean
theorem regionalAmount : delta% regionalRequest

def regionalRequest : Prop :=
  ∀ (ι : Type) (τ : ℝ) (D : Region) (S : Set (Joint ι τ D))
    [MeasurableSpace (Allowed S)] (μ : Measure (Allowed S))
    (i : ι) (C v Rs Rc : ℝ) (f : Slice τ D → ℝ) (value rate : Allowed S → ℂ)
    (space : Allowed S → Fin 3 → ℂ) (inner : Allowed S → Fin 12 → ℂ)
    (R : Set (Slice τ D)) (B₀ B₁ : ℝ),
    let W := {w : Allowed S | place i w ∈ R}
    let e := density i C v Rs Rc f value rate space inner
    0 < C → 0 < v → 0 < Rs → 0 < Rc → (∀ w : Allowed S, 0 < f (place i w)) →
    (∀ w a, inner w a = 0) → MeasurableSet W → IntegrableOn e W μ →
    let E := ∫ w in W, e w ∂μ
    0 ≤ E / C ^ 2 ∧
    (0 < E / C ^ 2 ↔
      0 < μ ({w | rate w ≠ 0 ∨ (∃ j, space w j ≠ 0) ∨ value w ≠ 0} ∩ W)) ∧
    ((B₁ + E) / C ^ 2 = B₀ / C ^ 2 ↔ B₁ - B₀ = -E)
```

</details>

<a id="dm-source-required"></a>

### B₁ · [DM.source_required](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L354)

**Premise** · The catalogue allows a direct observation and the source has no incident carrier.

**Inputs** · A catalogue, a source and evidence of a supported report in an allowed trial.

**Pseudocode** · Take the active route. With no incident carrier the first route reads a balanced projection, so its nonzero input requires internal variation. The second route already supplies temporary interference.

**Output** · At some event two internal readings differ, or the interference is confined to a bounded time interval and is nonzero somewhere. These alternatives give a necessary condition for observation.

**Uses** · [DM.Trial.needs_internal](#dm-trial-needs-internal), [DM.project_ne_requires_variation](#dm-project-ne-requires-variation)

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable {n : ℕ} {g : Grid n}
theorem source_required {C : Catalogue g} {s : Source} (hd : Direct C s)
    (ordinary : s.incident = none) :
    (∃ (x : Base) (a b : Fibre), s.wave (x,a) ≠ s.wave (x,b)) ∨
    (Temporary s.interference ∧ ∃ x, s.interference x ≠ 0)
```

</details>

<a id="darkmatter-noobservation"></a>

### B₂ · [DarkMatter.noObservation](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/DarkMatter.lean#L41)

**Premise** · The isolated source has no occupied internal component, second component or incident carrier.

**Inputs** · One catalogue and a profile q on spacetime.

**Pseudocode** · Assume a direct report and apply source_required. Equal internal readings contradict the first possibility. The zero second component makes the cross term vanish, contradicting the second.

**Output** · q ∉ B for this catalogue.

**Uses** · [DM.source_required](#dm-source-required)

<details><summary>Lean type</summary>

```lean
theorem noObservation {n : ℕ} {g : DM.Grid n} (cat : DM.Catalogue g) (q : Profile) :
    q ∉ B cat
```

</details>

<a id="dm-trial-needs-internal"></a>

### B₁ helper · [DM.Trial.needs_internal](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L328)

**Premise** · A report for this outcome has positive odds.

**Inputs** · A trial, a source, an outcome and proof of support.

**Pseudocode** · Split the support test by route type. Choose a nonzero term in the corresponding sum and extract the factors it requires.

**Output** · The recorded label changes. Some permitted route has a nonzero link and receiver projection, with either nonzero input or nonzero temporary interference at the source event.

**Uses** · [DM.Trial.supported_iff](#dm-trial-supported-iff), [DM.Trial.activeA](#dm-trial-activea), [DM.Route.a_required](#dm-route-a-required), [DM.Trial.activeB](#dm-trial-activeb), [DM.Route.b_required](#dm-route-b-required)

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable {n : ℕ} {g : Grid n}
variable (T : Trial g m r) (s : Source) (j : Fin m)
theorem needs_internal (h : T.supported s j) :
    T.changed j ∧ ∃ i, let l := T.route j i
      l.link l.carrier ≠ 0 ∧
      ((l.permitA l.carrier ∧ T.receiver.coeff (l.columnA l.carrier) T.atPoint ≠ 0 ∧
        l.receiveInput s ≠ 0) ∨
       (l.permitB l.carrier ∧ T.receiver.coeff (l.columnB l.carrier) T.atPoint ≠ 0 ∧
        Temporary s.interference ∧ s.interference l.fromPoint ≠ 0))
```

</details>

<a id="dm-trial-supported-iff"></a>

### B₁ helper · [DM.Trial.supported_iff](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L301)

**Premise** · A report requires a ready receiver, a carried outcome and a changed label.

**Inputs** · A trial, a source and one outcome.

**Pseudocode** · Replace positive odds by admission and a nonzero total amplitude. Split the total into the two route sums. Check both directions using the condition that the sums do not cancel.

**Output** · A report has positive odds exactly when it passes the gate, at least one route sum is nonzero and the two sums do not cancel.

**Uses** · [DM.odds_pos_iff](#dm-odds-pos-iff), [DM.Trial.carried_sum](#dm-trial-carried-sum)

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable {n : ℕ} {g : Grid n}
variable (T : Trial g m r) (s : Source) (j : Fin m)
theorem supported_iff : T.supported s j ↔ T.testA s j ∨ T.testB s j
```

</details>

<a id="dm-trial-carried-sum"></a>

### B₁ helper · [DM.Trial.carried_sum](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L297)

**Premise** · The outcome is marked as carried.

**Inputs** · A trial, a source and a carried outcome.

**Pseudocode** · Use the carried branch of the amplitude definition. Distribute the finite sum over addition.

**Output** · The total amplitude equals the sum of the input and temporary interference contributions.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable {n : ℕ} {g : Grid n}
variable (T : Trial g m r) (s : Source) (j : Fin m)
theorem carried_sum (h : T.carried j = true) :
    ∑ i, T.amp s j i = T.partA s j + T.partB s j
```

</details>

<a id="dm-odds-pos-iff"></a>

### B₁ helper · [DM.odds_pos_iff](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L164)

**Premise** · Odds are the outcome weight divided by the sum of all weights. At zero total Lean assigns zero to this quotient.

**Inputs** · Outcome gates, route amplitudes and an outcome index.

**Pseudocode** · Positive odds exclude zero weight. Conversely, an admitted nonzero amplitude gives a positive numerator and a positive denominator.

**Output** · Odds are positive exactly when the outcome passes its gate and its summed amplitude is nonzero.

**Uses** · [DM.weight_pos_iff](#dm-weight-pos-iff), [DM.weight_nonneg](#dm-weight-nonneg), [DM.normalizer_pos](#dm-normalizer-pos)

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable (g : Fin m → Gates) (A : Fin m → Fin r → ℂ)
theorem odds_pos_iff (j : Fin m) :
    0 < odds g A j ↔ Pass (g j) ∧ (∑ i, A j i) ≠ 0
```

</details>

<a id="dm-weight-pos-iff"></a>

### B₁ helper · [DM.weight_pos_iff](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L150)

**Premise** · An admitted outcome has weight equal to the squared norm of its summed amplitude. A rejected one has zero weight.

**Inputs** · Outcome gates, route amplitudes and an outcome index.

**Pseudocode** · Split on the gate. In the admitted case test when the squared norm is positive.

**Output** · Positive weight is equivalent to passing the gate with nonzero summed amplitude.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable (g : Fin m → Gates) (A : Fin m → Fin r → ℂ)
theorem weight_pos_iff (j : Fin m) :
    0 < weight g A j ↔ Pass (g j) ∧ (∑ i, A j i) ≠ 0
```

</details>

<a id="dm-weight-nonneg"></a>

### B₁ helper · [DM.weight_nonneg](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L144)

**Premise** · The gate selects either a squared norm or zero.

**Inputs** · Outcome gates, route amplitudes and an outcome index.

**Pseudocode** · Check each branch. A real square is nonnegative and the other branch is zero.

**Output** · Every outcome weight is nonnegative.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable (g : Fin m → Gates) (A : Fin m → Fin r → ℂ)
theorem weight_nonneg (j : Fin m) : 0 ≤ weight g A j
```

</details>

<a id="dm-normalizer-pos"></a>

### B₁ helper · [DM.normalizer_pos](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L160)

**Premise** · The specified outcome passes its gate and has nonzero summed amplitude.

**Inputs** · Outcome gates, route amplitudes and the specified outcome.

**Pseudocode** · Use this outcome as the witness in the test for a positive sum of weights.

**Output** · The denominator for the odds is positive.

**Uses** · [DM.normalizer_pos_iff](#dm-normalizer-pos-iff)

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable (g : Fin m → Gates) (A : Fin m → Fin r → ℂ)
theorem normalizer_pos (j : Fin m) (hp : Pass (g j)) (ha : (∑ i, A j i) ≠ 0) :
    0 < normalizer g A
```

</details>

<a id="dm-normalizer-pos-iff"></a>

### B₁ helper · [DM.normalizer_pos_iff](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L154)

**Premise** · The denominator sums the weights of a finite set of outcomes.

**Inputs** · Outcome gates and all route amplitudes.

**Pseudocode** · Use nonnegativity to reduce a positive sum to one positive term. Apply the test for positive weight.

**Output** · The denominator is positive exactly when some outcome passes its gate with nonzero summed amplitude.

**Uses** · [DM.weight_nonneg](#dm-weight-nonneg), [DM.weight_pos_iff](#dm-weight-pos-iff)

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable (g : Fin m → Gates) (A : Fin m → Fin r → ℂ)
theorem normalizer_pos_iff :
    0 < normalizer g A ↔ ∃ j, Pass (g j) ∧ (∑ i, A j i) ≠ 0
```

</details>

<a id="dm-trial-activea"></a>

### B₁ helper · [DM.Trial.activeA](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L318)

**Premise** · The input route test succeeds, including its nonzero sum condition.

**Inputs** · A trial, a source and an outcome passing the input route test.

**Pseudocode** · If every input term vanished, their finite sum would be zero.

**Output** · At least one input route has nonzero amplitude.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable {n : ℕ} {g : Grid n}
variable (T : Trial g m r) (s : Source) (j : Fin m)
theorem activeA (h : T.testA s j) :
    ∃ i, (T.route j i).A s T.receiver T.atPoint ≠ 0
```

</details>

<a id="dm-route-a-required"></a>

### B₁ helper · [DM.Route.a_required](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L238)

**Premise** · The input route has nonzero amplitude.

**Inputs** · A route, a source, a receiver mode and a receiver event.

**Pseudocode** · An unpermitted route returns zero. For a permitted route, a nonzero product requires every factor to be nonzero.

**Output** · The route has permission, a nonzero link, a nonzero receiver projection and a nonzero input.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable {n : ℕ} {g : Grid n}
theorem Route.a_required (l : Route g) (s : Source) (Z : Mode g) (x : Base)
    (h : l.A s Z x ≠ 0) :
    l.permitA l.carrier ∧ l.link l.carrier ≠ 0 ∧
    Z.coeff (l.columnA l.carrier) x ≠ 0 ∧
    l.receiveInput s ≠ 0
```

</details>

<a id="dm-trial-activeb"></a>

### B₁ helper · [DM.Trial.activeB](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L323)

**Premise** · The temporary interference route test succeeds, including its nonzero sum condition.

**Inputs** · A trial, a source and an outcome passing the temporary interference route test.

**Pseudocode** · If every interference term vanished, their finite sum would be zero.

**Output** · At least one temporary interference route has nonzero amplitude.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable {n : ℕ} {g : Grid n}
variable (T : Trial g m r) (s : Source) (j : Fin m)
theorem activeB (h : T.testB s j) :
    ∃ i, (T.route j i).B s T.receiver T.atPoint ≠ 0
```

</details>

<a id="dm-route-b-required"></a>

### B₁ helper · [DM.Route.b_required](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L249)

**Premise** · The temporary interference route has nonzero amplitude.

**Inputs** · A route, a source, a receiver mode and a receiver event.

**Pseudocode** · The route returns zero unless permitted and the interference is temporary. In the remaining case extract the nonzero factors of its product.

**Output** · The route has permission, a nonzero link and a nonzero receiver projection. The temporary interference is nonzero at the source event.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
variable {m r : ℕ}
variable {n : ℕ} {g : Grid n}
theorem Route.b_required (l : Route g) (s : Source) (Z : Mode g) (x : Base)
    (h : l.B s Z x ≠ 0) :
    l.permitB l.carrier ∧ l.link l.carrier ≠ 0 ∧
    Z.coeff (l.columnB l.carrier) x ≠ 0 ∧ Temporary s.interference ∧
    s.interference l.fromPoint ≠ 0
```

</details>

<a id="dm-project-ne-requires-variation"></a>

### B₁ helper · [DM.project_ne_requires_variation](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L60)

**Premise** · The analyser is balanced and the projection is nonzero at the chosen event.

**Inputs** · An internal sampling grid, an analyser profile, a wave and a spacetime event.

**Pseudocode** · Assume all internal readings agree there. Replace each sample by the value at one fixed internal point. The uniform projection vanishes, contradicting the nonzero projection.

**Output** · Two internal points give different wave values at the same event.

**Uses** · [DM.project_lifted](#dm-project-lifted)

<details><summary>Lean type</summary>

```lean
theorem project_ne_requires_variation {n : ℕ} (g : Grid n) (y : Fibre → ℂ)
    (w : Wave) (x : Base) (hy : Balanced g y) (hp : project g y w x ≠ 0) :
    ∃ q r : Fibre, w (x, q) ≠ w (x, r)
```

</details>

<a id="dm-project-lifted"></a>

### B₁ helper · [DM.project_lifted](https://github.com/ChrisBergstromBeamish/lean-proofs/blob/ebf4440905656882c54498e55331558678789a12/proof-chains/Chains/Receiver.lean#L53)

**Premise** · The weighted sum of the conjugated analyser samples is zero.

**Inputs** · An internal sampling grid, a balanced analyser profile, a spacetime wave and an event.

**Pseudocode** · Factor the common wave value out of the weighted sum. The remaining sum vanishes by balance.

**Output** · The projection of an internally uniform wave onto this analyser is zero.

**Uses** · No further project theorem in this chain.

<details><summary>Lean type</summary>

```lean
theorem project_lifted {n : ℕ} (g : Grid n) (y : Fibre → ℂ) (f : Base → ℂ)
    (x : Base) (hy : Balanced g y) : project g y (Lifted f) x = 0
```

</details>

## Reproduce the derivation

From the repository root, run the following with the pinned Lean toolchain and Python 3.10 or later.

```sh
cd proof-chains
lake exe cache get
lake build ProofChains
cd ..
python derivations/dark-matter/build.py --check
```

The check compares the inputs, theorem coverage, recorded calls, types and rendered Markdown. The call scan is specific to these files and names. Lean checks the proof. A reviewer must compare each explanation with its source. See the [workflow](../README.md).
