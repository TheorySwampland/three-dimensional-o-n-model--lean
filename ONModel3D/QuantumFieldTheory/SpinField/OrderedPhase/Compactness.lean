module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Compactness
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Moment

/-! Uniform even moments of vector readings give joint compactness in the
strong Schwartz dual. Restriction to each scalar component preserves the
seminorm bound. A weakly convergent sequence then needs no further
extraction for convergence of all mixed moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {laws : ℕ → FieldLaw N} {p : Seminorm ℝ (SpinTest N)} {μ : FieldLaw N}

def HasUniformEvenMoments (laws : ℕ → FieldLaw N) (p : Seminorm ℝ (SpinTest N)) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (f : SpinTest N),
    Integrable (fun ω : Field N => (ω f)^(2*m)) (laws j).toMeasure ∧
    (∫ ω : Field N, (ω f)^(2*m) ∂(laws j).toMeasure) ≤ C * (p f)^(2*m)

theorem HasUniformEvenMoments.comp (h : HasUniformEvenMoments laws p) (k : ℕ → ℕ) :
    HasUniformEvenMoments (laws ∘ k) p := by
  intro m
  obtain ⟨C,hC,H⟩ := h m
  exact ⟨C,hC,fun j => H (k j)⟩

theorem hasFieldLimit_of_tendsto (hw : Tendsto laws atTop (𝓝 μ))
    (h : HasUniformEvenMoments laws p) : HasFieldLimit atTop laws μ := by
  refine Critical.hasFieldLimit_of_even_moments hw fun i m f => ?_
  obtain ⟨C,_,H⟩ := h m
  exact ⟨C * (p (Critical.componentTest i f))^(2*m),fun j => H j (Critical.componentTest i f)⟩

theorem exists_fieldLimit_subseq (laws : ℕ → FieldLaw N) (p : Seminorm ℝ (SpinTest N))
    (hp : Continuous p) (h : HasUniformEvenMoments laws p) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧ HasFieldLimit atTop (laws ∘ k) μ := by
  obtain ⟨C,hC,H⟩ := h 1
  have hw : ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧ Tendsto (laws ∘ k) atTop (𝓝 μ) := by
    refine Critical.exists_weak_subseq laws fun i => ?_
    let L : Critical.RealTest →L[ℝ] SpinTest N := SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
    exact ⟨p.comp L.toLinearMap,C,hp.comp L.continuous,hC,fun j f => H j (L f)⟩
  obtain ⟨k,μ,hk,hμ⟩ := hw
  exact ⟨k,μ,hk,hasFieldLimit_of_tendsto hμ (h.comp k)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
