module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Event

/-! A finite-sum bound on the limiting linear moments implies a
common square estimate for all continuity events on these coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℝ} {Y : Ω → (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}

variable [IsFiniteMeasure ν] {Ω' : Type} [MeasurableSpace Ω'] {ρ : Measure Ω'}
    {A : ι → Ω' → (Fin k → ℝ)} {Z : ι → Ω' → ℝ} {C : ℝ} {m : Index k → ℝ}

theorem event_bound (hy : Regular ν Y) (ha : ∀ i, Measurable (A i))
    (hz : ∀ i, Weight ρ (Z i))
    (hi : ∀ i s, Integrable (fun σ => Z i σ * value (A i) s σ) ρ)
    (hc : 0 ≤ C) (hb : Gram ν Y m C)
    (hm : ∀ s, Tendsto (fun i => ∫ σ, Z i σ * value (A i) s σ ∂ρ) l (𝓝 (m s)))
    (he : MeasurableSet E)
    (hs : ∀ᵐ σ ∂ν, ∀ᶠ y in 𝓝 (Y σ), y ∈ E ↔ Y σ ∈ E) (hε : 0 < ε) :
    ∀ᶠ i in l,
      (∫ σ, Z i σ * E.indicator (fun _ => (1:ℝ)) (A i σ) ∂ρ)^2 ≤
        C * ν.real {σ | Y σ ∈ E} + ε := by
  let P (i) := (hz i).law (A i)
  have hp (i) (u : Fin k → ℝ) (n : ℕ) :
      Integrable (fun x => form u x ^ n) (P i).toMeasure :=
    (hz i).integrable (ha i) ((measurable_form u).pow_const n) (hi i (u,n))
  have ht (s : Index k) :
      Tendsto (fun i => ∫ x, form s.1 x ^ s.2 ∂(P i).toMeasure) l (𝓝 (m s)) :=
    (hm s).congr fun i => ((hz i).integral (ha i)
      (g := fun x => form s.1 x ^ s.2) ((measurable_form s.1).pow_const _)).symm
  obtain ⟨U,hU,hu⟩ := hy.represent hc hb ht
  filter_upwards [hu.bound hy hp hU he hs hε] with i hh
  rw [← (hz i).probability (ha i) he]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
