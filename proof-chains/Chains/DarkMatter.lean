import Chains.Regional
import Chains.Receiver

/-!
The candidate is one isolated M₃,₁ profile q. Both sides use that profile.
The caller supplies its time and physical spatial derivatives on the allowed
joint slice. Their correctness, the physical measure, and the identification
of positive E/C² with a gravitational contribution are model inputs.
Observability means direct support in the chosen receiver catalogue.
There is no assertion of cosmic abundance or of catalogue completeness.
-/

open FrameDomain MeasureTheory
namespace DarkMatter

abbrev Profile := DM.Base → ℂ

/-- No occupied internal mode, second component or incident carrier. -/
def isolated (q : Profile) : DM.Source := ⟨0, q, 0, none⟩

/-- Everything that contributes to gravity. The model counts this wave's
own free energy once. Other signed energy changes can still compensate it. -/
def A {ι : Type} {τ : ℝ} {D : Region} {S : Set (Joint ι τ D)}
    [MeasurableSpace (Allowed S)] (μ : Measure (Allowed S))
    (i : ι) (C : ℝ) (f : Slice τ D → ℝ)
    (rate : Profile → Allowed S → ℂ) (space : Profile → Allowed S → Fin 3 → ℂ)
    (R : Set (Slice τ D)) : Set Profile :=
  {q | 0 < (∫ w in {w : Allowed S | place i w ∈ R},
    RegionalWave.density i C f (rate q) (space q) (fun _ _ => 0) w ∂μ) / C ^ 2}

/-- Everything that can be observed. A possible direct report suffices. -/
def B {n : ℕ} {g : DM.Grid n} (cat : DM.Catalogue g) : Set Profile :=
  {q | DM.Direct cat (isolated q)}

/-- Neither source-side condition for a direct report can hold. -/
theorem noObservation {n : ℕ} {g : DM.Grid n} (cat : DM.Catalogue g) (q : Profile) :
    q ∉ B cat := by
  intro hd
  change DM.Direct cat (isolated q) at hd
  rcases DM.source_required hd rfl with ⟨x,a,b,h⟩ | ⟨_,x,h⟩
  · exact h rfl
  · exact h (by simp [isolated, DM.Source.interference, DM.cross])

/-- For this class only, membership in A ∖ B is equivalent to motion or
slope on a set of positive physical measure inside the chosen region. -/
theorem candidate {n : ℕ} {g : DM.Grid n} (cat : DM.Catalogue g)
    {ι : Type} {τ : ℝ} {D : Region} {S : Set (Joint ι τ D)}
    [MeasurableSpace (Allowed S)] (μ : Measure (Allowed S))
    (i : ι) (C : ℝ) (f : Slice τ D → ℝ)
    (rate : Profile → Allowed S → ℂ) (space : Profile → Allowed S → Fin 3 → ℂ)
    (R : Set (Slice τ D)) (q : Profile)
    (hC : 0 < C) (hf : ∀ w : Allowed S, 0 < f (place i w))
    (hW : MeasurableSet {w : Allowed S | place i w ∈ R})
    (he : IntegrableOn (RegionalWave.density i C f (rate q) (space q) (fun _ _ => 0))
      {w : Allowed S | place i w ∈ R} μ) :
    q ∈ A μ i C f rate space R \ B cat ↔
    0 < μ ({w | rate q w ≠ 0 ∨ ∃ j, space q w j ≠ 0} ∩ {w | place i w ∈ R}) := by
  have energy := RegionalWave.regionalAmount ι τ D S μ i C f (rate q) (space q)
    (fun _ _ => 0) R 0 0 hC hf (fun _ _ => rfl) hW he
  exact ⟨fun h => energy.2.1.mp h.1,
    fun hp => ⟨energy.2.1.mpr hp, noObservation cat q⟩⟩

end DarkMatter
