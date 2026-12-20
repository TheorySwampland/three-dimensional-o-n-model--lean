module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Smooth
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Fixed
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Convergence

/-! Use a fixed auxiliary average before passing from a large finite
neighborhood to the whole lattice. This is the uniformity in the buffer
in os/vector/surface.md, lines 3–10 and 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain PhaseDiagram

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {ρ : State N β}

theorem average_buffered (hp : IsPureGibbsState β ρ.val)
    (hu : ∀ ν, IsGibbsState β ν →
      (∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) ν = ν) → ν = ρ.val)
    {F : ProbabilityMeasure (SpinConfiguration N) → ProbabilityMeasure (SpinConfiguration N) → ℝ}
    (hf : Continuous (Function.uncurry F)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℕ, ∀ᶠ L in atTop, ∀ μ ν, Buffered k L w β μ → Buffered k L w β ν →
      |(∑ x ∈ face k L, F (translate x μ) (translate x ν)) / ((face k L).card : ℝ) -
        F ρ.val ρ.val| ≤ δ := by
  have hc : Continuous (fun z : State N β × State N β => F z.1.val z.2.val) :=
    hf.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  obtain ⟨b,hb⟩ := (average_uniform hp hu hc (half_pos (half_pos hδ))).exists
  obtain ⟨w,hw⟩ := fixed_region k b hf (F ρ.val ρ.val) hb (half_lt_self (half_pos hδ))
  exact ⟨w,smooth_region k b w hf (F ρ.val ρ.val) hδ hw⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
